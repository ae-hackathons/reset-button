import Cerny

/-!
A relative version of the fast-neighbour argument in Gu, Sec21 and
Sec21Asymp (Apache 2.0). The graph now lives on a reachable image.
One return word both merges the two marked points and goes to a high
degree vertex. The cost is the additional rank loss on the image.
-/
open Finset
namespace Cerny.Bridge
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}
open scoped Classical

def Hard (δ : Q → α → Q) (S : Finset Q) (t : ℕ) :=
  ∀ w : List α, w.length ≤ t → (img δ S w).card = S.card

noncomputable def M (δ : Q → α → Q) (R : Finset Q) (t : ℕ) :=
  R.sup (degE δ t R)

noncomputable def W (δ : Q → α → Q) (R S : Finset Q) (t : ℕ) :=
  R ∩ Wset δ S t

lemma W_mono (R S : Finset Q) {a b : ℕ} (h : a ≤ b) : W δ R S a ⊆ W δ R S b :=
  inter_subset_inter (Subset.refl R) (Wset_mono S h)

lemma M_mono (R : Finset Q) {a b : ℕ} (h : a ≤ b) : M δ R a ≤ M δ R b :=
  sup_mono_fun fun q _ => degE_mono h R q

omit [Fintype Q] in
lemma M_le (R : Finset Q) (t : ℕ) : M δ R t ≤ R.card := by
  apply Finset.sup_le
  intro q _
  exact card_filter_le _ _

omit [Fintype Q] in
lemma deg_le {R : Finset Q} {q : Q} (hq : q ∈ R) (t : ℕ) :
    degE δ t R q ≤ M δ R t := Finset.le_sup (f := degE δ t R) hq

variable {R S : Finset Q} {l B e V t : ℕ}

def Returns (δ : Q → α → Q) (R : Finset Q) (l B e : ℕ) :=
  ∀ (w : List α), w.length ≤ l → ∀ x : Q, ∀ z ∈ R,
    ∃ a : List α, (w ++ a).length ≤ B ∧ run δ x (w ++ a) = z ∧
      (R \ img δ R (w ++ a)).card ≤ e

theorem returns_of_image (hsc : StronglyConnected δ) {v : List α}
    (hr : R = img δ univ v) (hb : l + Fintype.card Q + v.length ≤ B)
    (he : Dmax δ (v.length+B) ≤ defi δ v + e) : Returns δ R l B e := by
  intro w hw x z hz
  obtain ⟨q,_,hq⟩ := mem_img.mp (hr ▸ hz : z ∈ img δ univ v)
  obtain ⟨u,hu,hu'⟩ := hsc.short (run δ x w) q
  have len : (w ++ (u ++ v)).length ≤ B := by simp only [List.length_append];omega
  refine ⟨u ++ v,len,by rw [run_append,run_append,hu',hq],?_⟩
  have sub : img δ R (w ++ (u ++ v)) ⊆ R := by
    rw [← List.append_assoc,img_append]
    exact (img_mono (subset_univ _) _).trans hr.ge
  have l' : (v ++ (w ++ (u ++ v))).length ≤ v.length+B := by
    rw [List.length_append];omega
  have g := (le_Dmax (δ:=δ) l').trans he
  have i := card_img_add_defi (δ:=δ) (v ++ (w ++ (u ++ v)))
  rw [img_append,←hr] at i
  have j := card_img_add_defi (δ:=δ) v
  rw [←hr] at j
  have d := card_sdiff_add_card_eq_card sub
  omega

lemma transfer (hR : R.Nonempty) (ret : Returns δ R l B e) (y : Q)
    (w : List α) (hw : w.length ≤ l) (t : ℕ) (T : Finset Q)
    (ht : ∀ a : List α, (w ++ a).length ≤ B → ∀ q ∈ R,
      run δ q (w ++ a) ≠ run δ y (w ++ a) →
      Mergeable δ t (run δ y (w ++ a)) (run δ q (w ++ a)) → q ∈ T) :
    M δ R t ≤ degE δ (t+B) T y + e := by
  obtain ⟨z,hz,hmax⟩ := exists_mem_eq_sup R hR (degE δ t R)
  obtain ⟨a,hb,hy,he⟩ := ret w hw y z hz
  let N := R.filter fun q => q ≠ z ∧ Mergeable δ t z q
  let X := N ∩ img δ R (w ++ a)
  have sub : N ⊆ X ∪ (R \ img δ R (w ++ a)) := by
    intro q hq
    by_cases h : q ∈ img δ R (w ++ a)
    · exact mem_union_left _ (mem_inter.mpr ⟨hq,h⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hq).1,h⟩)
  have hN : M δ R t = N.card := hmax
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have pull := pullback (δ:=δ) T (w ++ a) t y X (by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_inter.mp hq
    obtain ⟨p,hp,hpq⟩ := mem_img.mp h2
    have g := (mem_filter.mp h1).2
    have h : p ∈ T := ht a hb p hp (by rw [hpq,hy]; exact g.1) (by rw [hpq,hy];exact g.2)
    exact ⟨mem_img.mpr ⟨p,h,hpq⟩,by rw [hy]; exact g⟩)
  have m := degE_mono (δ:=δ) (show (w ++ a).length + t ≤ t+B by omega) T y
  omega

lemma scarce (hR : R.Nonempty) (ret : Returns δ R l B e) (hs : S ⊆ R)
    (hard : Hard δ S V) (ht : t+B ≤ V) {y : Q} (hy : y ∈ W δ R S l) :
    degE δ (t+B) S y + M δ R t ≤ M δ R (t+B) + e := by
  obtain ⟨hry,hw⟩ := mem_inter.mp hy
  obtain ⟨_,x,hx,_,w,hl,hxw⟩ := mem_filter.mp hw
  have p := transfer hR ret y w hl t (R \ S) (by
    intro a ha q hq hne hm
    refine mem_sdiff.mpr ⟨hq,?_⟩
    intro hqs
    have he : run δ x (w ++ a) = run δ y (w ++ a) := by rw [run_append,hxw,run_append]
    obtain ⟨b,hb,hb'⟩ := hm
    have eq := card_img_eq_iff.mp (hard ((w ++ a) ++ b) (by rw [List.length_append];omega))
      x hx q hqs (by rw [run_append,run_append δ q (w ++ a) b,he];exact hb')
    exact hne (eq ▸ he))
  have sum : degE δ (t+B) S y + degE δ (t+B) (R \ S) y ≤ degE δ (t+B) R y := by
    unfold degE
    rw [← card_union_of_disjoint (disjoint_left.mpr (by
      intro q h g;exact (mem_sdiff.mp (mem_filter.mp g).1).2 (mem_filter.mp h).1))]
    apply card_le_card
    intro q h
    rcases mem_union.mp h with f|f
    · exact mem_filter.mpr ⟨hs (mem_filter.mp f).1,(mem_filter.mp f).2⟩
    · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp f).1).1,(mem_filter.mp f).2⟩
  have h := deg_le (δ:=δ) hry (t+B)
  omega

theorem count (hR : R.Nonempty) (ret : Returns δ R l B e) (hs : S ⊆ R)
    (hard : Hard δ S V) (ht : t+B ≤ V) :
    S.card * M δ R t ≤ S.card * e + R.card * (M δ R (t+B) + e - M δ R t) +
      M δ R (t+B) * (W δ R S V \ W δ R S l).card := by
  classical
  let r := fun x y => y ≠ x ∧ Mergeable δ (t+B) x y
  have sym : ∀ x y, r x y → r y x := fun x y h => ⟨h.1.symm,h.2.symm⟩
  have lower : S.card * M δ R t ≤ S.card * e + ∑ x ∈ S, (R.filter (r x)).card := by
    have f (x : Q) (_ : x ∈ S) : M δ R t ≤ e + (R.filter (r x)).card := by
      rw [add_comm]
      exact transfer hR ret x [] (by simp) t R (by intro _ _ _ h _ _;exact h)
    simpa [sum_add_distrib] using sum_le_sum f
  rw [sum_card_filter_symm r sym S R] at lower
  let X := W δ R S V \ W δ R S l
  let D := M δ R (t+B) + e - M δ R t
  have xr : X ⊆ R := sdiff_subset.trans inter_subset_left
  have f (y : Q) (hy : y ∈ R) : (S.filter (r y)).card ≤ D + (if y ∈ X then M δ R (t+B) else 0) := by
    change degE δ (t+B) S y ≤ _
    split
    next =>
      apply le_add_left
      apply le_trans _ (deg_le hy (t+B))
      unfold degE
      exact card_le_card (filter_subset_filter _ hs)
    next hn =>
      by_cases old : y ∈ W δ R S l
      · have h := scarce hR ret hs hard ht old
        unfold D
        omega
      · have zero : degE δ (t+B) S y = 0 := by
          rw [degE,card_eq_zero,filter_eq_empty_iff]
          intro x hx h
          apply hn
          exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hy,mem_filter.mpr
            ⟨mem_univ _,x,hx,h.1,(h.2.symm).mono ht⟩⟩,old⟩
        omega
  have total := sum_le_sum f
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr xr] at total
  simp only [sum_const,smul_eq_mul] at total
  rw [mul_comm (M δ R (t+B)) _]
  exact lower.trans ((Nat.add_le_add_left total _).trans_eq (add_assoc _ _ _).symm)
end Cerny.Bridge
