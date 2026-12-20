import Faster.Robust
open Finset Filter Topology
namespace Cerny.Bridge
open scoped Classical
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

noncomputable def kills (δ : Q → α → Q) (S : Finset Q) (w : List α) :=
  S.offDiag.filter fun e => run δ e.1 w = run δ e.2 w

/- Keep one representative per image state. Both ends of a merged
pair belong to a union of at most twice the loss many points. -/
omit [Fintype Q] in
lemma endpoints (δ : Q → α → Q) (S : Finset Q) (w : List α) :
    (kills δ S w).card ≤ (2*(S.card-(img δ S w).card))^2 := by
  have reps : ∀ y ∈ img δ S w, ∃ x ∈ S, run δ x w = y := fun _ hy => mem_img.mp hy
  rcases S.eq_empty_or_nonempty with empty|⟨x,hx⟩
  · simp [kills,empty]
  let : Nonempty Q := ⟨x⟩
  choose! f hf h using reps
  let R := (img δ S w).image f
  have sub : R ⊆ S := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact hf y hy
  have eq : R.card = (img δ S w).card := by
    apply card_image_iff.mpr
    intro a ha b hb e
    exact (h _ ha).symm.trans ((congrArg (fun q => run δ q w) e).trans (h _ hb))
  let D := S \ R
  let U := D ∪ (img δ D w).image f
  have incl : kills δ S w ⊆ U ×ˢ U := by
    have aux (a b : Q) (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
        (e : run δ a w = run δ b w) : a ∈ U := by
      by_cases ra : a ∈ R
      · obtain ⟨y,hy,ya⟩ := mem_image.mp ra
        have ey : run δ a w = y := ya ▸ h _ hy
        have by' : run δ b w = y := e.symm.trans ey
        have bd : b ∈ D := by
          refine mem_sdiff.mpr ⟨hb,?_⟩
          intro br
          obtain ⟨z,hz,zb⟩ := mem_image.mp br
          have yz : y = z := by rw [← by',← zb];exact h _ hz
          exact ne (ya.symm.trans ((congrArg f yz).trans zb))
        exact mem_union_right _ (mem_image.mpr ⟨y,mem_img.mpr ⟨b,bd,by'⟩,ya⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,ra⟩)
    intro e he
    obtain ⟨p,q⟩ := mem_filter.mp he
    obtain ⟨a,b,ne⟩ := mem_offDiag.mp p
    exact mem_product.mpr ⟨aux _ _ a b ne q,aux _ _ b a ne.symm q.symm⟩
  have cap : U.card ≤ 2*(S.card - (img δ S w).card) := by
    have g : U.card ≤ D.card + D.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (card_img_le _ _)) _)
    have l : D.card + R.card = S.card := card_sdiff_add_card_eq_card sub
    omega
  exact (card_le_card incl).trans (by rw [card_product,sq];exact Nat.mul_le_mul cap cap)

theorem large_toll {k : ℕ} (hk : 1 ≤ k)
    (sy : Synchronizing δ) (slow : ¬ Short δ k) :
    ∃ S : Finset Q, 2 ≤ S.card ∧ Fintype.card Q < k*S.card ∧
      Toll δ (time (Fintype.card Q) (2*k)) S := by
  let R := ranks δ (time (Fintype.card Q) (2*k))
  have high : Fintype.card Q < k*R.card := many_ranks hk sy slow
  have pos : R.Nonempty := card_pos.mp (by by_contra! h;rw [show R.card = 0 by omega,mul_zero] at high;omega)
  let r := R.max' pos
  obtain ⟨l,w,c,t⟩ := mem_filter.mp (show r ∈ R from max'_mem R pos)
  have sub : R ⊆ Icc 1 r := by
    intro a ha
    exact mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (mem_Icc.mp (mem_filter.mp ha).1).1,le_max' _ a ha⟩
  have lb : R.card ≤ r := by simpa [Nat.card_Icc] using card_le_card sub
  exact ⟨_,(mem_Icc.mp l).1.trans c.ge,high.trans_le (Nat.mul_le_mul_left _ (lb.trans c.ge)),t⟩

theorem few_kills {k : ℕ} (hk : 1 ≤ k) (nb : 2*k ≤ Fintype.card Q)
    {S : Finset Q} (t : Toll δ (time (Fintype.card Q) (2*k)) S)
    (w : List α) (l : w.length ≤ Fintype.card Q^2) :
    (kills δ S w).card ≤ (8*k)^2 := by
  let T := time (Fintype.card Q) (2*k)
  have pos : 1 ≤ T := (show 1 ≤ Fintype.card Q by omega).trans (time_large (by omega) nb)
  have cap : Fintype.card Q^2 < 2*k*(T+1) := Nat.lt_mul_div_succ _ (by omega)
  apply (endpoints δ S w).trans
  apply Nat.pow_le_pow_left
  by_cases h : (img δ S w).card < S.card
  · have lt : T*(S.card-(img δ S w).card) < w.length := t w h
    have z : S.card-(img δ S w).card ≤ 4*k := by
      apply le_of_mul_le_mul_left _ (show 0 < T from pos)
      nlinarith only [lt,l,cap,Nat.mul_le_mul_left (2*k) (show T+1 ≤ 2*T by omega)]
    omega
  · omega
end Cerny.Bridge
