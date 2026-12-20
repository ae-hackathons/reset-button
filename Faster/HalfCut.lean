import Faster.Sides
open Finset
namespace Cerny.Faster
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}
open scoped Classical

lemma rank_arith {n t b e D : ℕ}
    (hn : 0 < n)
    (hb : 365*n ≤ 1000*(b-e))
    (hD : 1000*D ≤ 23*n)
    (ht : 497*n^2 ≤ 2000*t)
    (h : 2*t ≤ 2*Nat.choose (n-(b-e)) 2 + 2*(n*D)) : False := by
  have h1 : 1000*(n-(b-e)) ≤ 635*n := by omega
  have h2 := Nat.mul_le_mul h1 h1
  have h3 := Nat.mul_le_mul_left n hD
  set a := n-(b-e)
  have h4 : 2*Nat.choose a 2 ≤ a^2 := by
    rw [Nat.choose_two_right]
    have := Nat.div_mul_le_self (a*(a-1)) 2
    have := Nat.mul_le_mul_left a (show a-1 ≤ a by omega)
    nlinarith
  nlinarith only [h2,h3,h4,ht,h,Nat.mul_pos hn hn]

set_option maxHeartbeats 2000000 in
/-- For short images of density near one half, degree bounds force a
two-class cover unless the crossing pairs already exhaust the budget. -/
theorem half_cut (Su : Setup δ) (hsc : StronglyConnected δ)
    (hsync : Synchronizing δ) [Nonempty Q] (S : Finset Q)
    {n t t' D : ℕ} (hn : n = Fintype.card Q)
    (hn0 : 10000 ≤ n) (hk : 2 ≤ S.card)
    (hS : ∀ w : List α, w.length ≤ t' → (img δ S w).card = S.card)
    (ht : 497*n^2 ≤ 2000*t) (ht' : t + Su.L ≤ t')
    (hp : 2*n < Su.P) (he : 10000*Su.e ≤ n)
    (hlo : 494*n ≤ 1000*(Su.m - Su.e)) (hhi : 1000*Su.m ≤ 515*n)
    (hd : 493*n ≤ 1000*(Su.m - (Su.e + D)))
    (hint : ∀ u : List α, u.length ≤ Su.P → ∀ y ∈ img δ Su.R u,
      degE δ (t + Su.P) (img δ Su.R u) y < D) : False := by
  let d := Su.m - (Su.e + D)
  have hs (u : List α) (hu : u.length ≤ Su.P) (y) (hy : y ∈ img δ Su.R u) :
      d ≤ ((img δ Su.R u).filter (far δ (t + Su.P) y)).card := by
    have l := Su.Ru_loss u hu
    have a := hint u hu y hy
    have g := card_slow_add_degE (δ := δ) (t + Su.P) (img δ Su.R u) hy
    unfold d far
    omega
  have hE := SeqData.two_mul_le_pairsE_of_incomp hsync hk (show t ≤ t' by omega) hS
  have hc := cut_count Su hsc t d hs hE
  rw [← hn] at hc
  have hcap : 1000 * cut δ t (univ \ Su.R) Su.R ≤ 10*n^2 := by
    have g : 493*n ≤ 1000*d := hd
    have v := Nat.mul_le_mul_left n g
    have w := Nat.mul_le_mul_left n (show n-1 ≤ n by omega)
    nlinarith only [hc,ht,v,w]
  let b := 370*n/1000
  let ex := 122*n/1000
  have hx : b+ex ≤ d := by unfold b ex d; omega
  have bound (u v : List α) (hu : u.length ≤ Su.P) (hv : v.length ≤ Su.P)
      (eq : side Su.R (img δ Su.R u) = side Su.R (img δ Su.R v)) :
      ((img δ Su.R v).filter (fun y => ((img δ Su.R u).filter
          (far δ (t + Su.P) y)).card < b)).card ≤ ex := by
    have a := classify Su hn (by omega) hlo hhi hd hs hcap u v hu hv eq
    exact few_exceptions (hs v hv) (by unfold ex; omega) hx
  have hb : 365*n ≤ 1000*(b-Su.e) := by unfold b; omega
  have hall := Su.sec45_count hsc hsync S t t' b 2 D ex (side Su.R) hS hk ht' hint
    bound (by unfold d at hx; omega) (by omega) (by omega)
  rw [← hn] at hall
  exact rank_arith (by omega) hb (by omega) ht hall
end Cerny.Faster
