import Cerny
open Finset
namespace Cerny.Faster
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}
open scoped Classical

lemma apart (S : Finset Q) {V : ℕ}
    (hS : ∀ w : List α, w.length ≤ V → (img δ S w).card = S.card) :
    S.card + (Wset δ S V).card ≤ Fintype.card Q := by
  have dis : Disjoint S (Wset δ S V) := by
    rw [disjoint_left]
    intro y hy h
    obtain ⟨_,x,hx,ne,w,hw,eq⟩ := mem_filter.mp h
    have a := card_img_lt_of_ne (δ := δ) (w := w) hx hy ne eq
    rw [hS w hw] at a
    exact lt_irrefl _ a
  rw [← card_union_of_disjoint dis]
  exact card_le_univ _

lemma wide_round {n U d k x : ℕ} (hn : 0 < n) (hu : 69*n^2 ≤ 1000*U)
    (hd : 1000*d ≤ 6*n) (hk : 405*n ≤ 1000*k)
    (h : 2*U*500*k ≤ 2*n^3 + 3*n^2*500*d + 2*U*500*x) :
    240*n ≤ 1000*x := by
  by_contra! bad
  have a := Nat.mul_le_mul_left (n^2) hd
  have b := Nat.mul_le_mul_left U hk
  have c := Nat.mul_le_mul_left U bad.le
  have f := Nat.mul_le_mul_left n hu
  nlinarith only [h,a,b,c,f,pow_pos hn 3]

lemma early_round {n U d k x H : ℕ} (hn : 0 < n) (hu : 4*n^2 ≤ 10*H*U)
    (hd : 1000*H*d ≤ n) (hk : 405*n ≤ 1000*k)
    (h : 2*U*(200*H)*k ≤ 2*n^3 + 3*n^2*(200*H)*d + 2*U*(200*H)*x) :
    385*n ≤ 1000*x := by
  by_contra! bad
  have a := Nat.mul_le_mul_left (n^2) hd
  have b := Nat.mul_le_mul_left (H*U) hk
  have c := Nat.mul_le_mul_left (H*U) bad.le
  have f := Nat.mul_le_mul_left n hu
  nlinarith only [h,a,b,c,f,pow_pos hn 3]

/-- Two separated time windows force many distinct neighbors outside S. -/
theorem growth (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    (S : Finset Q) {n H : ℕ} (hn : n = Fintype.card Q) (hl : 1000000 ≤ H)
    (hnn : 1000*H^2 ≤ n) (hk : 405*n ≤ 1000*S.card)
    (hshort : 1000*H*Dmax δ n ≤ n)
    (hS : ∀ w : List α, w.length ≤ 90*n^2/1000 → (img δ S w).card = S.card) :
    6*n < 1000*Dmax δ (n^2/H) := by
  have hHp : 0 < H := by omega
  have hH2 : H ≤ H^2 := by nlinarith
  have hn' : 0 < n := by omega
  have hk' : 2 ≤ S.card := by omega
  let l := n^2/H
  let V := 90*n^2/1000
  let U := 70*n^2/1000
  let A := l/2
  have h1 : H*l ≤ n^2 := Nat.mul_div_le _ _
  have h2 : n^2 < H*(l+1) := Nat.lt_mul_div_succ _ hHp
  have h3 : 1000000*l ≤ n^2 := (Nat.mul_le_mul_right l hl).trans h1
  have h4 : n ≤ n^2 := by nlinarith
  have ht : U + 2*l*500 ≤ V := by unfold U V; omega
  have he : A + 2*n*(200*H) ≤ l := by
    have g := Nat.mul_le_mul_left n hnn
    have g' : H*(800*n*H+1) ≤ n^2 := by nlinarith
    have f : 800*n*H ≤ l := by nlinarith
    have : 2*(2*n*(200*H)) ≤ l := by nlinarith
    unfold A
    omega
  have hnL : n ≤ l := by nlinarith
  have hlV : l ≤ V := by omega
  have a := round_core (S := S) hsc hsync hk' hS (show Fintype.card Q-1 ≤ l by omega)
    (by norm_num : 1 ≤ 500) ht
  have b := round_core (S := S) hsc hsync hk'
    (fun w hw => hS w (hw.trans hlV)) (show Fintype.card Q-1 ≤ n by omega)
    (show 1 ≤ 200*H by omega) he
  have c := apart S hS
  rw [← hn] at a b c
  by_contra! bad
  have p := wide_round hn' (show 69*n^2 ≤ 1000*U by unfold U;omega) bad hk a
  have hu : 4*n^2 ≤ 10*H*A := by
    have v := Nat.mul_le_mul_left H (show l ≤ 2*A+1 by unfold A;omega)
    nlinarith
  have q := early_round hn' hu hshort hk b
  have s := card_le_card (show Wset δ S l \ Wset δ S n ⊆ Wset δ S l from sdiff_subset)
  have r := card_sdiff_add_card_eq_card (Wset_mono (δ := δ) S hlV)
  change S.card + (Wset δ S V).card ≤ n at c
  change 240*n ≤ 1000*(Wset δ S V \ Wset δ S l).card at p
  omega
end Cerny.Faster
