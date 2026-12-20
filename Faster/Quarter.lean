import Faster.Plateau
open Finset
namespace Cerny.Faster
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}
open scoped Classical

set_option maxHeartbeats 1600000 in
/-- A short word near a rank plateau rules out a long stall around rank n/4. -/
theorem quarter (Su : Setup δ) (hsc : StronglyConnected δ)
    (hsync : Synchronizing δ) [Nonempty Q] (S : Finset Q)
    {n t t' J I : ℕ} (hn : n = Fintype.card Q)
    (hn0 : 1000000 ≤ n) (hk : 2498*n ≤ 10000*S.card)
    (hS : ∀ w : List α, w.length ≤ t' → (img δ S w).card = S.card)
    (ht : 498*n^2 ≤ 2000*t)
    (hp : 2*n < Su.P) (he : 160000*Su.e ≤ n)
    (hlo : 4985*n ≤ 10000*Su.m) (hhi : 1000*Su.m ≤ 994*n)
    (hj : 85000 ≤ J) (hi : 1000000000 * 2^J ≤ I)
    (hroom : t + 2*Su.P + Su.B + I*(J*Su.B) + Su.L ≤ t') : False := by
  let d := if 1000*Su.m ≤ 515*n then (493*n+999)/1000 else
    if 1000*Su.m ≤ 800*n then (497*n+999)/1000 else (4994*n+9999)/10000
  let D := Su.m - Su.e - d
  have hm : Su.m ≤ n := by omega
  have hu : 100000*(Su.m+Su.e-D) ≤ 49942*n := by
    unfold D d
    split_ifs <;> omega
  have hg : 1000*(Su.m+Su.e-D)+n ≤ 1000*Su.m := by
    unfold D d
    split_ifs <;> omega
  have hnum := degree_numbers hn0 he hk hm hu hg (by
    unfold D d
    split_ifs <;> omega) hj hi
  have hp2 : 0 < 2^J := by positivity
  have hint := Su.slow_degree hsc hsync S t t' J I D hS hroom
    (by omega) (by omega) (by rw [← hn]; exact hnum.1) (by rw [← hn]; exact hnum.2)
  have hsize : 2 ≤ S.card := by omega
  by_cases h : 1000*Su.m ≤ 515*n
  · have dh : d = (493*n+999)/1000 := by simp [d,h]
    exact half_cut Su hsc hsync S hn (by omega) hsize hS (by omega : 497*n^2 ≤ 2000*t)
      (by omega) hp (by omega) (by omega) h (by unfold D; omega) hint
  have hs (u : List α) (hu' : u.length ≤ Su.P) (y) (hy : y ∈ img δ Su.R u) :
      d ≤ ((img δ Su.R u).filter (far δ (t + Su.P) y)).card := by
    have l := Su.Ru_loss u hu'
    have a := hint u hu' y hy
    have g := card_slow_add_degE (δ := δ) (t + Su.P) (img δ Su.R u) hy
    unfold far
    unfold D at a
    omega
  have hE := SeqData.two_mul_le_pairsE_of_incomp hsync hsize (show t ≤ t' by omega) hS
  have bound := Su.sec6_edges hsc t d hs hE
  rw [← hn] at bound
  by_cases h2 : 1000*Su.m ≤ 800*n
  · have dh : d = (497*n+999)/1000 := by simp [d,h,h2]
    exact middle_arith (by omega) (by omega) h2 (by omega) ht bound
  have dh : d = (4994*n+9999)/10000 := by simp [d,h,h2]
  exact wide_arith (by omega) (by omega) hhi (by omega) ht bound
end Cerny.Faster
