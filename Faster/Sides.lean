import Faster.Cut

/-! A two-class compression bound when a short image occupies about half the states. -/
open Finset
namespace Cerny.Faster
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}
open scoped Classical

def side (R X : Finset Q) : Fin 2 := if 2 * (X ∩ R).card ≥ X.card then 0 else 1

omit [Fintype Q] in
lemma side_close {X Y R : Finset Q} {n : ℕ}
    (hx : 494*n ≤ 1000*X.card)
    (hy : 494*n ≤ 1000*Y.card)
    (hR : 1000*R.card ≤ 515*n)
    (hr : 494*n ≤ 1000*R.card)
    (hU : (X ∪ Y ∪ R).card ≤ n)
    (hsx : 20*(X \ R).card < n ∨ 20*(X ∩ R).card < n)
    (hsy : 20*(Y \ R).card < n ∨ 20*(Y ∩ R).card < n)
    (he : side R X = side R Y) : 1000 * (Y \ X).card ≤ 122*n := by
  have a := card_sdiff_add_card_inter X R
  have b := card_sdiff_add_card_inter Y R
  have c := card_union_add_card_inter X Y
  have d := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at d
  have e := card_union_add_card_inter (X ∪ Y) R
  have f := card_sdiff_add_card_inter (X ∪ Y) R
  have g := card_union_le (X \ R) (Y \ R)
  have j : (X \ R) ∪ (Y \ R) = (X ∪ Y) \ R := by ext; simp; tauto
  rw [j] at g
  have h := card_union_le (X ∩ R) (Y ∩ R)
  rw [← union_inter_distrib_right] at h
  have k : ((X ∪ Y) ∩ R).card ≤ R.card := card_le_card inter_subset_right
  unfold side at he
  split_ifs at he <;> first | contradiction | omega

lemma classify (Su : Setup δ) {d t n : ℕ}
    (hn : n = Fintype.card Q) (hnp : 0 < n)
    (hlo : 494*n ≤ 1000*(Su.m - Su.e)) (hhi : 1000*Su.m ≤ 515*n)
    (hd : 493*n ≤ 1000*d)
    (hs : ∀ u : List α, u.length ≤ Su.P → ∀ y ∈ img δ Su.R u,
      d ≤ ((img δ Su.R u).filter (far δ (t + Su.P) y)).card)
    (hc : 1000 * cut δ t (univ \ Su.R) Su.R ≤ 10 * n^2)
    (u v : List α) (hu : u.length ≤ Su.P) (hv : v.length ≤ Su.P)
    (he : side Su.R (img δ Su.R u) = side Su.R (img δ Su.R v)) :
    1000*((img δ Su.R v) \ (img δ Su.R u)).card ≤ 122*n := by
  have fact (w : List α) (hw : w.length ≤ Su.P) :
      494*n ≤ 1000*(img δ Su.R w).card ∧
      (20*((img δ Su.R w) \ Su.R).card < n ∨ 20*((img δ Su.R w) ∩ Su.R).card < n) := by
    have l := Su.Ru_loss w hw
    have h : (img δ Su.R w).card ≤ Su.m := card_img_le _ _
    refine ⟨by omega,split_image (d := d) (t := t) ?_ (by omega) hd hc hnp⟩
    intro y hy
    refine (hs w hw y hy).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hz,hz',a⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hz',fun m => a (m.mono (by omega))⟩
  have ⟨a,b⟩ := fact u hu
  have ⟨c,e⟩ := fact v hv
  have r : 494*n ≤ 1000*Su.m := by omega
  exact side_close a c hhi
    r ((card_le_univ _).trans_eq hn.symm) b e he

omit [Fintype Q] in
lemma few_exceptions {X Y : Finset Q} {t b d ex : ℕ}
    (hs : ∀ y ∈ Y, d ≤ (Y.filter (far δ t y)).card)
    (h : (Y \ X).card ≤ ex) (hb : b + ex ≤ d) :
    (Y.filter (fun y => (X.filter (far δ t y)).card < b)).card ≤ ex := by
  apply le_trans _ h
  apply card_le_card
  intro y hy
  obtain ⟨a,c⟩ := mem_filter.mp hy
  have sub : Y.filter (far δ t y) ⊆ X.filter (far δ t y) ∪ (Y \ X) := by
    intro z hz
    obtain ⟨p,q⟩ := mem_filter.mp hz
    by_cases hz : z ∈ X
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,q⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨p,hz⟩)
  have le := (hs y a).trans ((card_le_card sub).trans (card_union_le _ _))
  omega

end Cerny.Faster
