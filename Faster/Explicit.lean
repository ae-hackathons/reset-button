import Faster.Main
/-!
The supremum argument adapts Cerny/Main18.lean by Qiyuan (Alex) Gu,
Apache 2.0. Here both bounds use a specified rational saving.
-/
open Filter Topology Finset
namespace Cerny.Faster
universe u

def makeScale (j k : ℕ) (hj : 85000 ≤ j) (hk : 160000 ≤ k) : Scale :=
  let i := 1000000000*2^j
  ⟨j,i,k,100000*(i*j+5)*(2^k+1),hj,le_rfl,hk,le_rfl⟩

def chosen : Scale := makeScale 85000 160000 le_rfl le_rfl

noncomputable def saving : ℝ := chosen.fee

theorem saving_pos : 0 < saving := chosen.tiny.1

theorem reset_bound : ∃ N : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q]
    (α : Type u) (δ : Q → α → Q), Synchronizing δ → N ≤ Fintype.card Q →
      ∃ w : List α, IsReset δ w ∧ (w.length : ℝ) ≤
        (1/8 - saving) * (Fintype.card Q : ℝ) ^ 3 :=
  cerny_main chosen

theorem maximum (b : Scale) : ∃ N : ℕ, ∀ n ≥ N,
    (Rmax n : ℝ) ≤ (1/8 - b.fee) * (n : ℝ)^3 := by
  obtain ⟨N,H⟩ := cerny_main.{0} b
  refine ⟨N, fun n hn => ?_⟩
  let ρ := 1/8 - b.fee
  have hnn : 0 ≤ ρ * (n:ℝ)^3 := mul_nonneg (by unfold ρ;linarith [b.tiny.2]) (by positivity)
  set S : Set ℕ := {ℓ | ∃ (α : Type) (δ : Fin n → α → Fin n), Synchronizing δ ∧ rt δ = ℓ} with hS
  have hbd : ∀ ℓ ∈ S, (ℓ : ℝ) ≤ ρ * (n : ℝ) ^ 3 := by
    rintro ℓ ⟨α, δ, hs, rfl⟩
    obtain ⟨w, hw, hl⟩ := H (Fin n) α δ hs (by simpa using hn)
    simp only [Fintype.card_fin] at hl
    have : rt δ ≤ w.length := by
      classical
      have h : ∃ ℓ, ∃ w : List α, w.length = ℓ ∧ IsReset δ w := ⟨_, w, rfl, hw⟩
      unfold rt
      rw [dite_eq_left h]
      exact Nat.find_min' h ⟨w, rfl, hw⟩
    exact (by exact_mod_cast this : (rt δ : ℝ) ≤ w.length).trans hl
  show ((sSup S : ℕ) : ℝ) ≤ _
  by_cases hne : S.Nonempty
  · have hbdd : BddAbove S := ⟨⌊ρ * (n : ℝ) ^ 3⌋₊, fun ℓ hℓ => Nat.le_floor (hbd ℓ hℓ)⟩
    exact hbd _ (Nat.sSup_mem hne hbdd)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, csSup_empty]
    simpa [ρ] using hnn

theorem asymptotic (b : Scale) :
    Filter.limsup (fun n : ℕ => (Rmax n : ℝ) / (n : ℝ) ^ 3) atTop ≤ 1/8 - b.fee := by
  obtain ⟨N,H⟩ := maximum b
  have hev : ∀ᶠ n in atTop, (Rmax n : ℝ) / (n : ℝ) ^ 3 ≤ 1/8 - b.fee := by
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    rw [div_le_iff₀ (by positivity)]
    exact H n ((le_max_left _ _).trans hn)
  have hco : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => (Rmax n : ℝ) / (n : ℝ) ^ 3) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
      (Eventually.of_forall (fun n => by positivity))
  exact Filter.limsup_le_of_le hco hev

theorem explicit_bound :
    Filter.limsup (fun n : ℕ => (Rmax n : ℝ) / (n : ℝ) ^ 3) atTop ≤ 1/8 - saving :=
  asymptotic chosen

end Cerny.Faster
