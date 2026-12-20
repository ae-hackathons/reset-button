import Faster.Fraction
/-!
Global reduction. The transfer from the strongly connected case and
the supremum argument follow Gu's Cerny/Main18.lean (Apache 2.0).
-/
open Filter Topology Finset
namespace Cerny.Bridge

def Universal : Prop :=
  Tendsto (fun n : ℕ => (Rmax n : ℝ)/(n : ℝ)^3) atTop (𝓝 0)

def UniformSC (k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (α : Type)
    (δ : Q → α → Q), StronglyConnected δ → Synchronizing δ → N ≤ Fintype.card Q →
      Short δ k

lemma max_of_words {N n : ℕ} (hn : N ≤ n) {ρ : ℝ} (hp : 0 ≤ ρ)
    (H : ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (α : Type)
      (δ : Q → α → Q), Synchronizing δ → N ≤ Fintype.card Q →
      ∃ w : List α, IsReset δ w ∧ (w.length : ℝ) ≤ ρ * (Fintype.card Q:ℝ)^3) :
    (Rmax n : ℝ) ≤ ρ * (n:ℝ)^3 := by
  have hnn : 0 ≤ ρ * (n:ℝ)^3 := mul_nonneg hp (by positivity)
  set S : Set ℕ := {ℓ | ∃ (α : Type) (δ : Fin n → α → Fin n), Synchronizing δ ∧ rt δ = ℓ} with hS
  have hbd : ∀ ℓ ∈ S, (ℓ : ℝ) ≤ ρ * (n : ℝ) ^ 3 := by
    rintro ℓ ⟨α, δ, hs, rfl⟩
    obtain ⟨w, hw, hl⟩ := H (Fin n) α δ hs (by simpa using hn)
    simp only [Fintype.card_fin] at hl
    exact (show (rt δ:ℝ) ≤ w.length by exact_mod_cast rt_le hw).trans hl
  show ((sSup S : ℕ) : ℝ) ≤ _
  by_cases hne : S.Nonempty
  · have hbdd : BddAbove S := ⟨⌊ρ * (n : ℝ) ^ 3⌋₊, fun ℓ hℓ => Nat.le_floor (hbd ℓ hℓ)⟩
    exact hbd _ (Nat.sSup_mem hne hbdd)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, csSup_empty]
    simpa using hnn


theorem global_of_uniform (unif : ∀ k ≥ 1, UniformSC k) : Universal := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (4/ε)
  have kp : (0:ℝ) < k := lt_trans (by positivity) hk
  have ke := (div_lt_iff₀ he).mp hk
  obtain ⟨N,H⟩ := unif k (by exact_mod_cast kp)
  let B := N^3+4*k+1
  have est (Q : Type) [Fintype Q] [DecidableEq Q] (α : Type)
      (δ : Q → α → Q) (sy : Synchronizing δ) (hn : B ≤ Fintype.card Q) :
      ∃ w : List α, IsReset δ w ∧ (w.length:ℝ) ≤ (3*ε/4) * (Fintype.card Q:ℝ)^3 := by
    have sc : ∀ (Q' : Type) [Fintype Q'] [DecidableEq Q'] (δ' : Q' → α → Q'),
        StronglyConnected δ' → Synchronizing δ' → N ≤ Fintype.card Q' →
        ∃ w : List α, IsReset δ' w ∧ (w.length:ℝ) ≤ (1/(k:ℝ))*(Fintype.card Q':ℝ)^3 := by
      intro Q' _ _ δ' hsc hsync hsize
      obtain ⟨w,hw,hl⟩ := H Q' α δ' hsc hsync hsize
      refine ⟨w,hw,?_⟩
      rw [one_div,inv_mul_eq_div,le_div_iff₀ kp,mul_comm]
      exact_mod_cast hl
    obtain ⟨w,hw,hl⟩ := reduce_sc (by positivity) sc Q δ sy
    refine ⟨w,hw,hl.trans ?_⟩
    set n := (Fintype.card Q : ℝ)
    have nn : (N:ℝ)^3+4*k+1 ≤ n := by unfold B at hn; unfold n; exact_mod_cast hn
    have n0 : (1:ℝ) ≤ n := by linarith [show (0:ℝ) ≤ (N:ℝ)^3 by positivity]
    have pow : (N:ℝ)^3 ≤ n^2 := by nlinarith
    have kn : 4*k ≤ n := by linarith [show (0:ℝ) ≤ (N:ℝ)^3 by positivity]
    have small : n^2 ≤ (1/(k:ℝ))*n^3 := by
      rw [one_div,inv_mul_eq_div,le_div_iff₀ kp]
      nlinarith only [mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ n by linarith) (sq_nonneg n)]
    have hdiv : (1/(k:ℝ)) ≤ ε/4 := by rw [div_le_iff₀ kp];linarith
    linarith only [small,pow,mul_le_mul_of_nonneg_right hdiv (show (0:ℝ) ≤ n^3 by positivity)]
  filter_upwards [eventually_ge_atTop B] with n hn
  have h1 : 0 < n := by unfold B at hn;omega
  have bound := max_of_words hn (by positivity) est
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  exact lt_of_le_of_lt bound (mul_lt_mul_of_pos_right (by linarith) (by positivity))

/-- No alphabet, cover or connectivity hypothesis on the global target.
A failure would force this same fixed scale for arbitrarily small errors. -/
theorem global_obstruction (fail : ¬ Universal) :
    ∃ (A : AutSeq.{0}) (k i : ℕ), Tendsto A.n atTop atTop ∧ 1 ≤ k ∧ 8*k ≤ i ∧
      (∀ m, ¬ Short (A.δ m) k) ∧
      ∀ h : ℕ, 1 ≤ h → ∃ᶠ m in atTop, Thin A (8*k) i h m := by
  have no := mt global_of_uniform fail
  push Not at no
  obtain ⟨k,hk,bad⟩ := no
  have key : ∀ n : ℕ, ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (α : Type)
      (δ : Q → α → Q), StronglyConnected δ ∧ Synchronizing δ ∧ n ≤ Fintype.card Q ∧
        ¬ Short δ k := by
    intro n
    unfold UniformSC at bad
    push Not at bad
    exact bad n
  choose Q fin dec α δ sc sy size slow using key
  let A : AutSeq.{0} := ⟨Q,fin,dec,α,δ,sc,sy⟩
  have big : Tendsto A.n atTop atTop := tendsto_atTop_mono size tendsto_id
  obtain ⟨i,hi,thin⟩ := fixed_scale A big k hk (Eventually.frequently (Eventually.of_forall slow))
  exact ⟨A,k,i,big,hk,hi,slow,fun h hh => (thin h hh).mono (fun _ g => g.2)⟩
end Cerny.Bridge
