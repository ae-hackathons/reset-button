import Faster.GrowthStep
open Finset
namespace Cerny.Bridge
universe u w
variable {Q : Type u} {α : Type w} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

/-- A large short image with uniformly sparse internal merger graph. -/
def Sparse (δ : Q → α → Q) (k i g : ℕ) :=
  ∃ v : List α, v.length ≤ time (Fintype.card Q) g ∧
    Fintype.card Q ≤ k * (img δ univ v).card ∧
    g * M δ (img δ univ v) (time (Fintype.card Q) i) < Fintype.card Q

def Width (δ : Q → α → Q) (A : Finset Q) (k j b d : ℕ) :=
  ∃ v : List α, v.length ≤ time (Fintype.card Q) j ∧
    Dmax δ (time (Fintype.card Q) b) ≤ defi δ v ∧
    d * Fintype.card Q ≤ 2*k * (W δ (img δ univ v) (img δ A v) (time (Fintype.card Q) j)).card

lemma advance {k j a b d g N : ℕ} {A : Finset Q}
    (hsc : StronglyConnected δ) (ha : (2*j)*N ≤ a)
    (hj : 1 ≤ j) (hN : N = 16*k*g) (hN' : 1 ≤ N) (hg : g ≤ a)
    (hna : 4*a ≤ Fintype.card Q)
    (hsize : Fintype.card Q ≤ k*A.card)
    (hard : Hard δ A (2*time (Fintype.card Q) j))
    (drop : N*(Dmax δ (time (Fintype.card Q) a) - Dmax δ (time (Fintype.card Q) b)) ≤ Fintype.card Q)
    (h : Width δ A k (4*a) b d) :
    Sparse δ k (2*j) g ∨ Width δ A k j b (d+1) := by
  obtain ⟨v,hv,hd,hw⟩ := h
  set n := Fintype.card Q
  let l := time n (4*a)
  let V := time n j
  let R := img δ univ v
  let S := img δ A v
  have jap : j ≤ a := le_trans (by omega : j ≤ 2*j)
    ((Nat.le_mul_of_pos_right _ hN').trans ha)
  have ap : 0 < a := by omega
  have np : 0 < n := by omega
  have leV : l ≤ V := time_anti n hj (by omega)
  have nl : n ≤ l := time_large (by omega) hna
  have hs : S.card = A.card := hard v (by omega)
  have sz : n ≤ k*S.card := by rw [hs];exact hsize
  have sr : S ⊆ R := img_mono (subset_univ _) _
  have rk := sz.trans (Nat.mul_le_mul_left k (card_le_card sr))
  have hr : R.Nonempty := card_pos.mp (by by_contra! bad;rw [show R.card = 0 by omega,mul_zero] at rk;omega)
  have hr' : Hard δ S V := by
    intro u hu
    change (img δ (img δ A v) u).card = S.card
    rw [← img_append,hs]
    exact hard _ (by rw [List.length_append];omega)
  by_cases small : g * M δ R (time n (2*j)) < n
  · have gp : 0 < g := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hN;omega)
    exact Or.inl ⟨v,hv.trans (time_anti n gp (by omega)),rk,small⟩
  right
  let e := Dmax δ (time n a) - Dmax δ (time n b)
  have hl := time_scale n (d:=4) ap (le_of_eq (mul_comm a 4))
  have ret : Returns δ R l (3*l) e := by
    apply returns_of_image hsc (v:=v) rfl (by omega)
    have q := Dmax_mono (δ:=δ) (show v.length+3*l ≤ time n a by omega)
    unfold e
    omega
  have gain := grow rfl np hr sr ret hr' sz (le_of_not_gt small) hN hN' drop (room hj hN' ha)
  have sum := card_sdiff_add_card_eq_card (W_mono (δ:=δ) R S leV)
  have p := congrArg (fun z => 2*k*z) sum
  change d*n ≤ 2*k*(W δ R S l).card at hw
  refine ⟨v,hv.trans leV,hd,?_⟩
  change (d+1)*n ≤ 2*k*(W δ R S V).card
  rw [mul_add] at p
  rw [add_mul,one_mul]
  omega

def Plan (k : ℕ) (g : ℕ → ℕ) (j b d : ℕ) : Prop :=
  ∀ {Q : Type u} {α : Type w} [Fintype Q] [DecidableEq Q]
    (δ : Q → α → Q) (A : Finset Q), StronglyConnected δ →
      b ≤ Fintype.card Q → Fintype.card Q ≤ k*A.card →
      Hard δ A (2*time (Fintype.card Q) j) →
      (∃ i, j ≤ i ∧ i ≤ b ∧ Sparse δ k i (g i)) ∨ Width δ A k j b d

lemma Width.weaken {k j b c d : ℕ} {A : Finset Q} (h : Width δ A k j b d)
    (hp : 0 < b) (hc : b ≤ c) : Width δ A k j c d := by
  obtain ⟨v,hv,hd,hw⟩ := h
  exact ⟨v,hv,(Dmax_mono (time_anti _ hp hc)).trans hd,hw⟩

lemma plan (k : ℕ) (hk : 1 ≤ k) (g : ℕ → ℕ) (hg : ∀ i, 1 ≤ g i) (d : ℕ) :
    ∀ j : ℕ, 1 ≤ j → ∃ b ≥ j, Plan.{u,w} k g j b d := by
  induction d with
  | zero =>
    intro j hj
    refine ⟨j,le_rfl,?_⟩
    intro Q α _ _ δ A _ _ _ _
    obtain ⟨v,hv,hd⟩ := Dmax_spec (δ:=δ) (time (Fintype.card Q) j)
    exact .inr ⟨v,hv,hd,by simp⟩
  | succ d ih =>
    intro j hj
    have aux (a : ℕ) : ∃ b ≥ 4*a+1, Plan.{u,w} k g (4*a+1) b d := ih _ (by omega)
    choose next big ok using aux
    let N := 16*k*g (2*j)
    have np : 1 ≤ N := Nat.mul_pos (by omega) (hg _)
    let base := 2*j*N + g (2*j)
    let idx (i : ℕ) := next^[i] base
    have i0 : idx 0 = base := rfl
    have istep (i) : idx (i+1) = next (idx i) := Function.iterate_succ_apply' next i _
    have inc (i) : 4*idx i + 1 ≤ idx (i+1) := by rw [istep]; exact big _
    have mono : Monotone idx := monotone_nat_of_le_succ (fun i => by have := inc i;omega)
    have sta : 2*j ≤ base := (Nat.le_mul_of_pos_right _ np).trans (Nat.le_add_right _ _)
    have pos (i) : 0 < idx i := by have := mono (Nat.zero_le i); omega
    refine ⟨idx N,by have := mono (Nat.zero_le N);omega,?_⟩
    intro Q α _ _ δ A sc hn sz hard
    let n := Fintype.card Q
    let f (i) := Dmax δ (time n (idx i))
    have anti (i) : f (i+1) ≤ f i := Dmax_mono (time_anti _ (pos i) (mono (Nat.le_succ i)))
    obtain ⟨i,hi,drop⟩ := exists_small_drop f anti N n np
      (by have h : f 0 ≤ n := Dmax_le _;omega)
    have low : base ≤ idx i := mono (Nat.zero_le i)
    have up : idx (i+1) ≤ idx N := mono hi
    have large := inc i
    have step : Plan.{u,w} k g (4*idx i+1) (idx (i+1)) d := by rw [istep]; exact ok _
    have sub := time_anti n hj (show j ≤ 4*idx i+1 by omega)
    rcases step δ A sc (up.trans hn) sz (fun w hw => hard w (hw.trans (Nat.mul_le_mul_left 2 sub))) with
      ⟨z,l,r,s⟩ | h
    · exact Or.inl ⟨z,by omega,r.trans up,s⟩
    have ha : 2*j*N ≤ idx i := (Nat.le_add_right _ _).trans low
    have hi' : g (2*j) ≤ idx i := (Nat.le_add_left _ _).trans low
    obtain ⟨v,hv,hd,hw⟩ := h
    have tv := time_anti n (show 0 < 4*idx i by have := pos i;omega) (Nat.le_succ _)
    have subw := W_mono (δ:=δ) (img δ univ v) (img δ A v) tv
    have wid : Width δ A k (4*idx i) (idx (i+1)) d :=
      ⟨v,hv.trans tv,hd,hw.trans (Nat.mul_le_mul_left _ (card_le_card subw))⟩
    rcases advance sc ha hj rfl np hi' (by omega) sz hard drop wid with sparse | wide
    · exact Or.inl ⟨2*j,by omega,by omega,sparse⟩
    · exact Or.inr (wide.weaken (pos _) up)
end Cerny.Bridge
