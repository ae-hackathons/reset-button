import Faster.Obstruction
open Finset
namespace Cerny.Bridge
universe u w
variable {Q : Type u} {α : Type w} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}
open scoped Classical

/-- A bounded family of images covers the entire continuation of a
single short prefix. Each image is near the minimum rank at time 2d. -/
def Cover (δ : Q → α → Q) (p d h : ℕ) :=
  ∃ seed : List α, seed.length ≤ d ∧ ∃ U : Fin p → List α,
    (∀ j, (U j).length ≤ d ∧
      h * (Dmax δ (2*d) - defi δ (U j)) ≤ Fintype.card Q) ∧
    ∀ w : List α, ∃ j, img δ univ (seed ++ w) ⊆ img δ univ (U j)

lemma inside {R : Finset Q} {s t : ℕ} {w : List α} (ht : w.length+s ≤ t) :
    M δ (img δ R w) s ≤ M δ R t := by
  apply Finset.sup_le
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_img.mp hy
  unfold degE
  have h := pullback (δ:=δ) R w s x ((img δ R w).filter
    (fun z => z ≠ run δ x w ∧ Mergeable δ s (run δ x w) z)) (fun _ hp => mem_filter.mp hp)
  exact (h.trans (degE_mono ht R x)).trans (deg_le hx _)

lemma pairs_bound (X : Finset Q) (s : ℕ) :
    (pairsE δ s X).card ≤ Fintype.card Q * M δ X s := by
  let f (x : Q) := (X.filter fun y => y ≠ x ∧ Mergeable δ s x y).image (Prod.mk x)
  have sub : pairsE δ s X ⊆ X.biUnion f := by
    intro xy h
    obtain ⟨⟨hx,hy⟩,hne,hm⟩ := mem_pairsE.mp h
    exact mem_biUnion.mpr ⟨xy.1,hx,mem_image.mpr
      ⟨xy.2,mem_filter.mpr ⟨hy,hne.symm,hm⟩,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have cap : ∑ x ∈ X, (f x).card ≤ ∑ _x ∈ X, M δ X s :=
    sum_le_sum (fun _ hx => card_image_le.trans (deg_le hx s))
  rw [sum_const,smul_eq_mul] at cap
  exact cap.trans (Nat.mul_le_mul_right _ (card_le_univ X))

lemma enlarge (X Y : Finset Q) (s : ℕ) :
    (pairsE δ s X).card ≤ (pairsE δ s Y).card + 2*Fintype.card Q*(X \ Y).card := by
  let Z := X \ Y
  have sub : pairsE δ s X ⊆ pairsE δ s Y ∪ ((Z ×ˢ univ) ∪ (univ ×ˢ Z)) := by
    intro xy h
    obtain ⟨⟨hx,hy⟩,hh⟩ := mem_pairsE.mp h
    by_cases a : xy.1 ∈ Y
    · by_cases b : xy.2 ∈ Y
      · exact mem_union_left _ (mem_pairsE.mpr ⟨⟨a,b⟩,hh⟩)
      exact mem_union_right _ (mem_union_right _ (mem_product.mpr
        ⟨mem_univ _,mem_sdiff.mpr ⟨hy,b⟩⟩))
    exact mem_union_right _ (mem_union_left _ (mem_product.mpr
      ⟨mem_sdiff.mpr ⟨hx,a⟩,mem_univ _⟩))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans ?_) _))
  rw [card_product,card_product,card_univ]
  unfold Z
  exact le_of_eq (by ring)

lemma one_image {s t d h n : ℕ} {v a : List α}
    (hn : n = Fintype.card Q) (hv : v.length ≤ d) (ha : a.length ≤ d)
    (gap : h*(Dmax δ (2*d) - defi δ a) ≤ n)
    (small : h*M δ (img δ univ v) t ≤ n) (room : d+s ≤ t) :
    h*(pairsE δ s (img δ univ a)).card ≤ 3*n^2 := by
  let X := img δ univ a
  let Y := img δ (img δ univ v) a
  have sub : Y ⊆ X := img_mono (subset_univ _) _
  have dl := le_Dmax (δ:=δ) (show (v++a).length ≤ 2*d by rw [List.length_append];omega)
  have d1 := card_img_add_defi (δ:=δ) a
  have d2 := card_img_add_defi (δ:=δ) (v++a)
  rw [img_append] at d2
  have c := card_sdiff_add_card_eq_card sub
  have miss : h*(X \ Y).card ≤ n := by
    apply le_trans _ gap
    apply Nat.mul_le_mul_left
    change X.card + _ = _ at d1
    change Y.card + _ = _ at d2
    omega
  have quick : h*M δ Y s ≤ n :=
    (Nat.mul_le_mul_left h (inside (w:=a) (by omega : a.length+s ≤ t))).trans small
  have f := enlarge (δ:=δ) X Y s
  have b := pairs_bound (δ:=δ) Y s
  rw [← hn] at f b
  change h*(pairsE δ s X).card ≤ _
  nlinarith only [Nat.mul_le_mul_left h f,Nat.mul_le_mul_left h b,
    Nat.mul_le_mul_left n quick,Nat.mul_le_mul_left n miss]

theorem cover_count {p d h s t n : ℕ} {v : List α} {A : Finset Q}
    (sy : Synchronizing δ) (hn : n = Fintype.card Q)
    (hc : Cover δ p d h) (hv : v.length ≤ d)
    (small : h*M δ (img δ univ v) t ≤ n) (room : d+s ≤ t)
    (hs : 2 ≤ A.card) (hard : Hard δ A t) :
    h*(2*s) ≤ p*(3*n^2) := by
  obtain ⟨seed,hl,U,good,all⟩ := hc
  let S := img δ A seed
  have sz : S.card = A.card := hard seed (by omega)
  have comp : ∃ w : List α, (img δ S w).card < S.card := by
    obtain ⟨w,hw⟩ := sy
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact ⟨w,card_img_lt_of_ne hx hy hxy (hw x y)⟩
  obtain ⟨τ,_,⟨w,hwl,hc'⟩,⟨C⟩⟩ := exists_chain δ S comp
  have st : s ≤ τ := by
    by_contra! bad
    have eq := hard (seed++w) (by rw [List.length_append];omega)
    rw [img_append] at eq
    exact (ne_of_lt hc') (eq.trans sz.symm)
  let P (j : Fin p) := pairsE δ s (img δ univ (U j))
  have lb := C.two_mul_le_of_mem s st (univ.biUnion P) (by
    intro i hi hi'
    obtain ⟨j,hj⟩ := all (C.word i)
    rw [img_append] at hj
    have sub : C.sets i ⊆ img δ univ (U j) := by
      rw [C.sets_eq]
      exact (img_mono (img_mono (subset_univ A) seed) _).trans hj
    have x := sub (C.mem1 i hi)
    have y := sub (C.mem2 i hi)
    have m := (C.merge i hi).mono (by omega : τ-i ≤ s)
    exact ⟨mem_biUnion.mpr ⟨j,mem_univ _,mem_pairsE.mpr ⟨⟨x,y⟩,C.ne i hi,m⟩⟩,
      mem_biUnion.mpr ⟨j,mem_univ _,mem_pairsE.mpr ⟨⟨y,x⟩,(C.ne i hi).symm,m.symm⟩⟩⟩)
  have cap : ∑ j, h*(P j).card ≤ ∑ _j : Fin p, 3*n^2 := by
    apply sum_le_sum
    intro j _
    exact one_image hn hv (good j).1 (hn ▸ (good j).2) small room
  rw [← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at cap
  exact (Nat.mul_le_mul_left _ (lb.trans card_biUnion_le)).trans cap
end Cerny.Bridge
