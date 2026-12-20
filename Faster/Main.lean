import Faster.Edge
/-!
Quantitative version of the final argument in Cerny/Main18.lean
by Qiyuan (Alex) Gu (Apache 2.0). We start the sequence at length n,
then use three windows near the two critical values of the defect.
-/
open Filter Topology Finset
namespace Cerny.Faster
universe u

theorem final_contra (A : AutSeq.{u}) (𝓕 : Ultrafilter ℕ) (hbig : Tendsto A.n (𝓕 : Filter ℕ) atTop)
    {b : Scale} (bad : Bad A 𝓕 b) : False := by
  have ht : Tendsto (fun k => (A.n k:ℝ) / (A.n k:ℝ)^2) (𝓕 : Filter ℕ) (𝓝 0) := by
    have hv : Tendsto (fun k => (A.n k:ℝ)) (𝓕 : Filter ℕ) atTop :=
      tendsto_natCast_atTop_atTop.comp hbig
    refine (tendsto_inv_atTop_zero.comp hv).congr' ?_
    filter_upwards [hbig.eventually (eventually_ge_atTop 1)] with k hk
    have hp : (0:ℝ) < A.n k := by exact_mod_cast hk
    simp only [Function.comp_apply]
    field_simp
  obtain ⟨Su,J,hP,he,hB,htL,hJ,hJB⟩ := setup_seq A 𝓕 hbig A.n ht
  let D : SeqData A 𝓕 := ⟨Su,J,hbig,hP,he,hB,hJ,hJB⟩
  obtain ⟨c,hc,hclim⟩ := exists_ulim (𝓕 := 𝓕) (fun k => (D.Cdef k : ℝ) / A.n k) 0 1
    (Eventually.of_forall (fun k => ⟨by positivity, by
      apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      exact_mod_cast Nat.sub_le _ _⟩))
  by_cases lo : c ≤ 100000*b.fee
  · exact exclude_edge D htL c hclim hc.1 hc.2 (.inl lo) bad
  by_cases mid : c ≤ 32/100
  · exact contra_I D c hclim (.inl ⟨le_of_not_ge lo,mid⟩) bad
  by_cases l : c ≤ 1/2 - 1/10000000000
  · exact contra_mid D c hclim (le_of_not_ge mid) l bad
  by_cases u : c ≤ 1/2 + 1/10000000000
  · exact exclude_edge D htL c hclim hc.1 hc.2 (.inr ⟨le_of_not_ge l,u⟩) bad
  exact contra_I D c hclim (.inr ⟨le_of_not_ge u,hc.2⟩) bad

theorem cerny_sc (b : Scale) : ∃ N : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q]
    (α : Type u) (δ : Q → α → Q), StronglyConnected δ → Synchronizing δ → N ≤ Fintype.card Q →
      ∃ w : List α, IsReset δ w ∧ (w.length : ℝ) ≤ (1/8 - 2*b.fee) * (Fintype.card Q : ℝ) ^ 3 := by
  by_contra H
  have key : ∀ k : ℕ, ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (α : Type u)
      (δ : Q → α → Q), StronglyConnected δ ∧ Synchronizing δ ∧ k ≤ Fintype.card Q ∧
        ∀ w : List α, IsReset δ w → (1/8 - 2*b.fee) * (Fintype.card Q : ℝ) ^ 3 <
          w.length := by
    intro k
    by_contra hk
    apply H
    refine ⟨k, ?_⟩
    intro Q _ _ α δ hsc hsy hN
    by_contra hw
    apply hk
    refine ⟨Q, inferInstance, inferInstance, α, δ, hsc, hsy, hN, ?_⟩
    intro w hw'
    by_contra hlt
    push Not at hlt
    exact hw ⟨w, hw', hlt⟩
  choose Q hfin hdeq α δ hsc hsy hN hbad using key
  let A : AutSeq.{u} := ⟨Q, hfin, hdeq, α, δ, hsc, hsy⟩
  let 𝓕 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hid : Tendsto (fun k : ℕ => k) (𝓕 : Filter ℕ) atTop :=
    (Filter.hyperfilter_le_cofinite).trans Nat.cofinite_eq_atTop.le
  have hbig : Tendsto A.n (𝓕 : Filter ℕ) atTop :=
    tendsto_atTop_mono (fun k => hN k) hid
  apply final_contra A 𝓕 hbig (b := b)
  unfold Bad
  filter_upwards [hid.eventually (eventually_ge_atTop 1)] with k hk
  have : Nonempty (Q k) := Fintype.card_pos_iff.mp (hk.trans (hN k))
  obtain ⟨w, hwr, hwl⟩ := reset_of_lam (A.sync k)
  have h1 := hbad k w hwr
  rw [hwl] at h1
  exact h1

theorem cerny_main (b : Scale) : ∃ N : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q]
    (α : Type u) (δ : Q → α → Q), Synchronizing δ → N ≤ Fintype.card Q →
      ∃ w : List α, IsReset δ w ∧ (w.length : ℝ) ≤ (1/8 - b.fee) * (Fintype.card Q : ℝ) ^ 3 := by
  obtain ⟨N0,H⟩ := cerny_sc.{u} b
  set ρ' := 1/8 - 2*b.fee
  have hρ'0 : 0 ≤ ρ' := by unfold ρ';linarith [b.tiny.2]
  set g := b.fee
  have hg0 : 0 < g := b.tiny.1
  obtain ⟨N1,hN1⟩ : ∃ N1 : ℕ, 4 / g ≤ N1 := exists_nat_ge _
  refine ⟨max (N0 ^ 2) (N1 + 1), ?_⟩
  intro Q _ _ α δ hsync hN
  obtain ⟨w,hw,hl⟩ := reduce_sc hρ'0 (fun Q' _ _ δ' => H Q' α δ') Q δ hsync
  refine ⟨w,hw,hl.trans ?_⟩
  rw [show 1/8 - g = ρ' + g by unfold ρ';ring]
  set n : ℝ := (Fintype.card Q : ℝ) with hn
  have hnN1 : (N1 : ℝ) + 1 ≤ n := by
    have : N1 + 1 ≤ Fintype.card Q := (le_max_right _ _).trans hN
    rw [hn]; exact_mod_cast this
  have hnN0 : ((N0 : ℝ)) ^ 2 ≤ n := by
    have : N0 ^ 2 ≤ Fintype.card Q := (le_max_left _ _).trans hN
    rw [hn]; exact_mod_cast this
  have hgn : 4 ≤ g * n := by
    have h1 := (div_le_iff₀ hg0).1 hN1
    have h2 := mul_le_mul_of_nonneg_left (show (N1 : ℝ) ≤ n by linarith) hg0.le
    linarith
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) ≤ N1 := Nat.cast_nonneg _
    linarith
  have hn2 : n ^ 2 ≤ g / 4 * n ^ 3 := by
    have : n ^ 2 * 4 ≤ n ^ 2 * (g * n) := mul_le_mul_of_nonneg_left hgn (by positivity)
    nlinarith
  have hN03 : (N0 : ℝ) ^ 3 ≤ n ^ 2 := by
    have h0 : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
    by_cases hN0 : (N0 : ℝ) ≤ 1
    · have : (N0 : ℝ) ^ 3 ≤ 1 := by
        calc (N0 : ℝ) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ h0 hN0 3
          _ = 1 := by norm_num
      nlinarith
    · push Not at hN0
      have h3 : (N0 : ℝ) ^ 3 ≤ (N0 : ℝ) ^ 4 := pow_le_pow_right₀ hN0.le (by norm_num)
      have h4 : (N0 : ℝ) ^ 4 = ((N0 : ℝ) ^ 2) ^ 2 := by ring
      have h5 : ((N0 : ℝ) ^ 2) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hnN0 2
      linarith
  have : (ρ' + g) * n ^ 3 = ρ' * n ^ 3 + g * n ^ 3 := by ring
  nlinarith

end Cerny.Faster
