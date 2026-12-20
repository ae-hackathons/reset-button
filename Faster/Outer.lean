import Faster.Windows
/-!
Quantitative margins away from the endpoints.
The limiting arguments adapt Cerny/Final18.lean by Qiyuan (Alex) Gu,
Apache 2.0. We vary the split and track an explicit gap.
-/
open Filter Topology Finset
namespace Cerny
universe u
namespace Faster
variable {A : AutSeq.{u}} {𝓕 : Ultrafilter ℕ}

open SeqData
noncomputable def Scale.fee (b : Scale) : ℝ := 1/(1000000000000*(b.H : ℝ))

lemma Scale.tiny (b : Scale) : 0 < b.fee ∧ b.fee ≤ 1/1000000000000000000 := by
  have h : (1000000 : ℝ) ≤ b.H := by exact_mod_cast b.big
  have hp : (0 : ℝ) < b.H := by linarith
  unfold fee
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

def Bad (A : AutSeq.{u}) (𝓕 : Ultrafilter ℕ) (b : Scale) :=
  ∀ᶠ k in (𝓕 : Filter ℕ),
    (1/8 - 2*b.fee) * (A.n k : ℝ) ^ 3 < lam (A.δ k) (A.n k - 1)

lemma Bad.weaken {b : Scale} (bad : Bad A 𝓕 b) (x : ℝ) (hx : 2*b.fee ≤ x) :
    ∀ᶠ k in (𝓕 : Filter ℕ),
      (1/8 - x) * (A.n k : ℝ) ^ 3 < lam (A.δ k) (A.n k - 1) := by
  unfold Bad at bad
  filter_upwards [bad] with k hk
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hk

theorem contra_I (D : SeqData A 𝓕) (c : ℝ)
    (hclim : Tendsto (fun k => (D.Cdef k : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 c))
    {b : Scale} (hc : (100000*b.fee ≤ c ∧ c ≤ 32/100) ∨ (1/2 + 1/10000000000 ≤ c ∧ c ≤ 1))
    (hbad : Bad A 𝓕 b) : False := by
  have hfee := b.tiny
  have hc0 : 0 ≤ c := by rcases hc with h | h <;> linarith [h.1]
  have hc1 : c ≤ 1 := by rcases hc with h | h <;> linarith [h.2]
  have hI : (∫ x in (0 : ℝ)..(1 - c), gc c x) ≤ 1/8 - 4*b.fee := by
    rw [integral_gc_eq hc0 hc1 (by linarith)]
    rcases hc with ⟨l,r⟩|⟨l,r⟩
    · rw [max_eq_left (show 0 ≤ 1-2*c by linarith)]
      have ha : 36/100 ≤ 1-2*c := by linarith
      have hb : 4/100 ≤ 1-3*c := by linarith
      have hm := mul_le_mul ha hb (by norm_num) (by linarith)
      nlinarith only [mul_le_mul_of_nonneg_left hm hc0,l,hfee.1]
    · rw [max_eq_right (show 1-2*c ≤ 0 by linarith)]
      have hm := mul_le_mul (show 1/4 ≤ c^2 by nlinarith)
        (show 1/5000000000 ≤ 2*c-1 by linarith) (by norm_num) (by positivity)
      nlinarith only [hm,hfee.2]
  set I := ∫ s in (0 : ℝ)..(1 - c), gc c s with hIdef
  set gap := 1/8 - I with hgap
  have hgap0 : 0 < gap := by linarith [hfee.1]
  set ε := gap / 16 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, 1 / ε ≤ N0 := exists_nat_ge _
  have hnear := hclim.eventually (Ioo_mem_nhds (show c - ε < c by linarith) (show c < c + ε by linarith))
  have hev : ∀ᶠ k in (𝓕 : Filter ℕ), False := by
    filter_upwards [lam_bound_gen D c hclim hc0 hc1 ε hε, hbad.weaken (gap / 2) (by linarith),
      D.hL ε hε, hnear, D.n_ge (N0 + 2)] with k hgen hbk hLk hnk hn
    set n : ℝ := (A.n k : ℝ) with hn'
    have hnR : (N0 : ℝ) + 2 ≤ n := by rw [hn']; exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by have : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _; linarith
    have hεn : 1 ≤ ε * n := by
      have h1 := (div_le_iff₀ hε).1 hN0
      have h2 := mul_le_mul_of_nonneg_left (show (N0 : ℝ) ≤ n by linarith) hε.le
      linarith
    -- the integral bound
    have hCn : D.Cdef k ≤ A.n k := Nat.sub_le _ _
    have hxR : (((A.n k - D.Cdef k : ℕ) : ℝ) / A.n k) = 1 - (D.Cdef k : ℝ) / A.n k := by
      have hn0 : (A.n k : ℝ) ≠ 0 := by rw [← hn']; exact hnpos.ne'
      rw [Nat.cast_sub hCn, sub_div, div_self hn0]
    have hint := integral_gc_close hc0 hc1 (a := ((A.n k - D.Cdef k : ℕ) : ℝ) / A.n k)
      (b := 1 - c) (by positivity) (by linarith)
    have hclose : |((A.n k - D.Cdef k : ℕ) : ℝ) / A.n k - (1 - c)| ≤ ε := by
      rw [hxR, abs_le]; constructor <;> linarith [hnk.1, hnk.2]
    have hint' : ∫ x in (0 : ℝ)..(((A.n k - D.Cdef k : ℕ) : ℝ) / A.n k), gc c x ≤ I + ε / 2 := by
      linarith
    -- assemble
    have hn3 : (0 : ℝ) ≤ n ^ 3 := by positivity
    have h1 : n ^ 3 * (∫ x in (0 : ℝ)..(((A.n k - D.Cdef k : ℕ) : ℝ) / A.n k), gc c x) ≤
        n ^ 3 * (I + ε / 2) := mul_le_mul_of_nonneg_left hint' hn3
    have h2 : ((D.Su k).L : ℝ) ≤ ε * n ^ 3 := by
      have : ε * n ^ 2 ≤ ε * n ^ 3 := by
        have : n ^ 2 ≤ n ^ 3 := by nlinarith
        exact mul_le_mul_of_nonneg_left this hε.le
      linarith
    have h3 : (ε * n + 1) * n ^ 2 / 2 ≤ ε * n ^ 3 := by nlinarith
    have h4 : (1/8 - gap / 2) * n ^ 3 < n ^ 3 * (I + ε / 2) + 3 * ε * n ^ 3 := by
      linarith
    have h5 : n ^ 3 * (I + ε / 2) + 3 * ε * n ^ 3 = (I + 7 * ε / 2) * n ^ 3 := by ring
    rw [h5] at h4
    have hlt : I + 7 * ε / 2 < 1/8 - gap / 2 := by rw [hεdef]; linarith
    have : (I + 7 * ε / 2) * n ^ 3 < (1/8 - gap / 2) * n ^ 3 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    linarith
  obtain ⟨k, hk⟩ := hev.exists
  exact hk

lemma arith_sq2 {x ε : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (x + ε) ^ 2 ≤ x ^ 2 + 2 * ε := by nlinarith

set_option maxHeartbeats 1000000 in
/-- The case 0.32 ≤ c ≤ 1/2 − 10⁻¹⁰ (Section 7.1). -/
theorem contra_mid (D : SeqData A 𝓕) (c : ℝ)
    (hclim : Tendsto (fun k => (D.Cdef k : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 c))
    (hc1 : 32/100 ≤ c) (hupper : c ≤ 1/2 - 1/10000000000)
    {b : Scale} (hbad : Bad A 𝓕 b) : False := by
  have hc0 : 0 ≤ c := by linarith
  have hc1' : c ≤ 1 := by linarith
  have hc2 : c < 1/2 := by linarith
  have hfee := b.tiny
  have hM : (1/2 - c) ^ 2 / 4 + (∫ x in (0 : ℝ)..(1/2), gc c x) ≤ 1/8 - 4*b.fee := by
    rw [integral_gc_eq hc0 hc1' (by linarith), max_eq_left (show 0 ≤ 1-2*c by linarith)]
    have q : 3/100 ≤ -c^2+2*c-1/2 := by nlinarith
    have hm := mul_le_mul (show 1/10000000000 ≤ 1/2-c by linarith) q (by norm_num) (by linarith)
    nlinarith only [hm,hfee.2]
  set J0 := ∫ s in (0 : ℝ)..(1/2), gc c s with hJ0
  set M := (1/2 - c) ^ 2 / 4 + J0 with hMdef
  set gap := 1/8 - M with hgap
  have hgap0 : 0 < gap := by linarith [hfee.1]
  set ε := min (gap / 64) ((1/2 - c) / 4) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by linarith)
  have hεg : ε ≤ gap / 64 := min_le_left _ _
  have hεc : ε ≤ (1/2 - c) / 4 := min_le_right _ _
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, 4 / ε ≤ N0 := exists_nat_ge _
  have hnear := hclim.eventually (Ioo_mem_nhds (show c - ε < c by linarith) (show c < c + ε by linarith))
  have hev : ∀ᶠ k in (𝓕 : Filter ℕ), False := by
    filter_upwards [D.step_unif c hclim hc0 hc1' ε ε hε hε, hbad.weaken (gap / 2) (by linarith),
      D.hL ε hε, hnear, D.n_ge (N0 + 4)] with k hstep hbk hLk hnk hn
    have : Nonempty (A.Q k) := Fintype.card_pos_iff.1 (by simp only [AutSeq.n_def] at hn; omega)
    set nn := A.n k with hnn
    set n : ℝ := (nn : ℝ) with hn'
    have hnR : (N0 : ℝ) + 4 ≤ n := by rw [hn']; exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by have : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _; linarith
    have hεn : 4 ≤ ε * n := by
      have h1 := (div_le_iff₀ hε).1 hN0
      have h2 := mul_le_mul_of_nonneg_left (show (N0 : ℝ) ≤ n by linarith) hε.le
      linarith
    set C := D.Cdef k with hC
    have hCR_lo : (c - ε) * n < C := by
      have := hnk.1; rw [lt_div_iff₀ hnpos] at this; exact this
    have hCR_hi : (C : ℝ) < (c + ε) * n := by
      have := hnk.2; rw [div_lt_iff₀ hnpos] at this; exact this
    set H0 := nn / 2 with hH0
    have hH0R : (H0 : ℝ) ≤ n / 2 := by
      have : 2 * H0 ≤ nn := Nat.mul_div_le nn 2
      have : (2 * H0 : ℝ) ≤ nn := by exact_mod_cast this
      rw [hn']; linarith
    have hH0R' : n / 2 - 1 ≤ (H0 : ℝ) := by
      have : nn ≤ 2 * H0 + 1 := by omega
      have : (nn : ℝ) ≤ 2 * H0 + 1 := by exact_mod_cast this
      rw [hn']; linarith
    have hCH : C ≤ H0 := by
      have hce : (c + ε) * n < 1/2 * n := mul_lt_mul_of_pos_right (by linarith) hnpos
      have : (C : ℝ) < n / 2 := by linarith only [hCR_hi, hce]
      have h2 : (2 * C : ℝ) < nn := by rw [← hn']; linarith
      have h3 : 2 * C < nn := by exact_mod_cast h2
      omega
    have hH0n : 2 * H0 ≤ nn := Nat.mul_div_le nn 2
    have hn4 : 4 ≤ Fintype.card (A.Q k) := by simp only [hnn, AutSeq.n_def] at hn; omega
    -- first half
    have hfh := first_half (δ := A.δ k) (A.sync k) hCH hH0n hn4
    have hL : (lam (A.δ k) C : ℝ) ≤ (D.Su k).L := by exact_mod_cast D.lamC_le k
    -- second half
    have hH0le : H0 ≤ nn - 1 := by omega
    have ht := lam_telescope (δ := A.δ k) (A.sync k) hH0le (le_refl _)
    have hs := sum_steps (δ := A.δ k) (A.sync k) hc0 hc1' hε.le hε.le (a := H0) hH0le
      (by omega) (fun r hr1 hr2 hr3 => hstep r (hCH.trans hr1) hr2 hr3)
    simp only [← AutSeq.n_def] at hs hfh
    rw [← hnn] at hs hfh
    rw [← hn'] at hs hfh
    have hcast : ((lam (A.δ k) (nn - 1) : ℕ) : ℝ) = (lam (A.δ k) H0 : ℝ) +
        ∑ r ∈ Ico H0 (nn - 1), ((lam (A.δ k) (r + 1) - lam (A.δ k) r : ℕ) : ℝ) := by
      rw [ht]; push_cast; ring
    -- the integral
    have hHn : H0 ≤ nn := by omega
    have hxR : ((nn - H0 : ℕ) : ℝ) / n = 1 - (H0 : ℝ) / n := by
      rw [Nat.cast_sub hHn, ← hn', sub_div, div_self hnpos.ne']
    have hint := integral_gc_close hc0 hc1' (a := ((nn - H0 : ℕ) : ℝ) / n) (b := 1/2)
      (by positivity) (by norm_num)
    have hclose : |((nn - H0 : ℕ) : ℝ) / n - 1/2| ≤ ε := by
      rw [hxR, abs_le]
      have h1 : (H0 : ℝ) / n ≤ 1/2 := by rw [div_le_iff₀ hnpos]; linarith
      have h2 : 1/2 - ε ≤ (H0 : ℝ) / n := by
        rw [le_div_iff₀ hnpos]
        have : 1 ≤ ε * n := by linarith
        linarith
      constructor <;> linarith
    have hint' : ∫ x in (0 : ℝ)..(((nn - H0 : ℕ) : ℝ) / n), gc c x ≤ J0 + ε / 2 := by linarith
    -- assemble
    have hn3 : (0 : ℝ) ≤ n ^ 3 := by positivity
    have k1 : n ^ 3 * (∫ x in (0 : ℝ)..(((nn - H0 : ℕ) : ℝ) / n), gc c x) ≤ n ^ 3 * (J0 + ε / 2) :=
      mul_le_mul_of_nonneg_left hint' hn3
    have hHC0 : (0 : ℝ) ≤ (H0 : ℝ) - C := by
      have : (C : ℝ) ≤ H0 := by exact_mod_cast hCH
      linarith
    have hHC : (H0 : ℝ) - C ≤ (1/2 - c + ε) * n := by linarith
    have k2 : n * ((H0 : ℝ) - C) ^ 2 / 4 ≤ n ^ 3 * ((1/2 - c) ^ 2 / 4 + ε / 2) := by
      have h1 : ((H0 : ℝ) - C) ^ 2 ≤ ((1/2 - c + ε) * n) ^ 2 := pow_le_pow_left₀ hHC0 hHC 2
      have h2 : (1/2 - c + ε) ^ 2 ≤ (1/2 - c) ^ 2 + 2 * ε :=
        arith_sq2 (by linarith) (by linarith) hε.le (by linarith)
      have h3 : n * ((H0 : ℝ) - C) ^ 2 / 4 ≤ n * ((1/2 - c + ε) * n) ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_left h1 hnpos.le; linarith
      have h4 : n * ((1/2 - c + ε) * n) ^ 2 / 4 = n ^ 3 * (1/2 - c + ε) ^ 2 / 4 := by ring
      have h5 : n ^ 3 * (1/2 - c + ε) ^ 2 / 4 ≤ n ^ 3 * ((1/2 - c) ^ 2 + 2 * ε) / 4 := by
        have := mul_le_mul_of_nonneg_left h2 hn3; linarith
      have h6 : n ^ 3 * ((1/2 - c) ^ 2 + 2 * ε) / 4 = n ^ 3 * ((1/2 - c) ^ 2 / 4 + ε / 2) := by ring
      linarith
    have hn2n3 : n ^ 2 ≤ ε / 4 * n ^ 3 := by
      have : n ^ 2 * 4 ≤ n ^ 2 * (ε * n) := mul_le_mul_of_nonneg_left hεn (by positivity)
      have e : n ^ 2 * (ε * n) = ε * n ^ 3 := by ring
      linarith only [this, e]
    have k3 : ((n : ℝ) + 1) * (lam (A.δ k) C : ℝ) ≤ 2 * ε * n ^ 3 := by
      have h1 : ((n : ℝ) + 1) * (lam (A.δ k) C : ℝ) ≤ ((n : ℝ) + 1) * (ε * n ^ 2) :=
        mul_le_mul_of_nonneg_left (hL.trans hLk) (by positivity)
      have h23 : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2' : ε * n ^ 2 ≤ ε * n ^ 3 := mul_le_mul_of_nonneg_left h23 hε.le
      have e : ((n : ℝ) + 1) * (ε * n ^ 2) = ε * n ^ 3 + ε * n ^ 2 := by ring
      linarith only [h1, h2', e]
    have k4 : (ε * n + 1) * n ^ 2 / 2 ≤ ε * n ^ 3 := by
      have e : (ε * n + 1) * n ^ 2 / 2 = ε * n ^ 3 / 2 + n ^ 2 / 2 := by ring
      have hεn3' : 0 ≤ ε * n ^ 3 := mul_nonneg hε.le hn3
      linarith only [e, hn2n3, hεn3']
    rw [hcast] at hbk
    have hJM : (M + 6 * ε) * n ^ 3 = n ^ 3 * ((1/2 - c) ^ 2 / 4 + ε / 2) + n ^ 3 * (J0 + ε / 2) +
        5 * ε * n ^ 3 := by rw [hMdef]; ring
    have hfin : (1/8 - gap / 2) * n ^ 3 < (M + 6 * ε) * n ^ 3 := by
      rw [hJM]
      have hεn3 : 0 ≤ ε * n ^ 3 := mul_nonneg hε.le hn3
      linarith only [hbk, hfh, hs, k1, k2, k3, k4, hn2n3, hεn3]
    have hlt : M + 6 * ε < 1/8 - gap / 2 := by linarith
    have : (M + 6 * ε) * n ^ 3 < (1/8 - gap / 2) * n ^ 3 := mul_lt_mul_of_pos_right hlt (by positivity)
    linarith
  obtain ⟨k, hk⟩ := hev.exists
  exact hk

end Faster
end Cerny
