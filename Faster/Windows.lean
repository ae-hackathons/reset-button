import Faster.Growth
import Faster.Quarter
open Finset
namespace Cerny.Faster
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}
open scoped Classical

def Fast (δ : Q → α → Q) (k p : ℕ) : Prop :=
  ∀ S : Finset Q, k * Fintype.card Q ≤ 10000 * S.card →
    ∃ w : List α, w.length ≤ p * Fintype.card Q ^ 2 / 10000 ∧
      (img δ S w).card < S.card

structure Scale where
  J : ℕ
  I : ℕ
  K : ℕ
  H : ℕ
  hj : 85000 ≤ J
  hi : 1000000000*2^J ≤ I
  hk : 160000 ≤ K
  hh : 100000 * (I*J+5) * (2^K+1) ≤ H

lemma Scale.big (b : Scale) : 1000000 ≤ b.H := by
  have hI : 1000000000 ≤ b.I := by
    have e := b.hi
    have : 0 < 2^b.J := by positivity
    omega
  have h := Nat.mul_le_mul hI b.hj
  have h' := Nat.le_mul_of_pos_right (100000 * (b.I*b.J+5)) (Nat.succ_pos (2^b.K))
  exact le_trans (by nlinarith only [h]) (h'.trans b.hh)

lemma Scale.room (b : Scale) {n L : ℕ} (hn : 1000*b.H^2 ≤ n)
    (hL : L ≤ 2^b.K * (n^2/b.H + 3*n)) :
    10000*((b.I*b.J+5)*(L+3*n)) ≤ n^2 := by
  have hl := b.big
  have ha : 3*b.H ≤ n := by nlinarith
  have h1 := Nat.mul_div_le (n^2) b.H
  have h2 : b.H*(n^2/b.H+3*n) ≤ 2*n^2 := by nlinarith
  have h3 : L+3*n ≤ (2^b.K+1)*(n^2/b.H+3*n) := by nlinarith [Nat.zero_le (n^2/b.H)]
  have h4 := Nat.mul_le_mul_right (n^2/b.H+3*n) b.hh
  have h5 := Nat.mul_le_mul_left (b.I*b.J+5) h3
  nlinarith only [h2,h4,h5,Nat.zero_le (n^2)]

lemma hard_of_not_fast {k p : ℕ} (h : ¬ Fast δ k p) :
    ∃ S : Finset Q, k*Fintype.card Q ≤ 10000*S.card ∧
      ∀ w : List α, w.length ≤ p*Fintype.card Q^2/10000 → (img δ S w).card = S.card := by
  unfold Fast at h
  push Not at h
  obtain ⟨S,hk,g⟩ := h
  exact ⟨S,hk,fun w hw => le_antisymm (card_img_le _ _) (g w hw)⟩

set_option maxHeartbeats 1600000 in
theorem window_choice (b : Scale) (hsc : StronglyConnected δ)
    (hsync : Synchronizing δ) [Nonempty Q]
    (hn : 1000*b.H^2 ≤ Fintype.card Q)
    (hd : 1000*b.H*Dmax δ (Fintype.card Q) ≤ Fintype.card Q ∨
      6*Fintype.card Q ≤ 1000*Dmax δ (Fintype.card Q^2/b.H)) :
    Fast δ 4050 900 ∨ Fast δ 4985 5 ∨ Fast δ 2498 2492 := by
  by_contra! bad
  obtain ⟨A,ha,ha'⟩ := hard_of_not_fast bad.1
  obtain ⟨B,hb,hb'⟩ := hard_of_not_fast bad.2.1
  obtain ⟨S,hs,hs'⟩ := hard_of_not_fast bad.2.2
  set n := Fintype.card Q with ndef
  have hl := b.big
  have hK := b.hk
  have nn : 1000000 ≤ n := by nlinarith
  have hD : 6*n ≤ 1000*Dmax δ (n^2/b.H) := by
    rcases hd with hd|hd
    · exact (growth hsc hsync A ndef hl hn (by omega) hd (fun w hw => ha' w (by omega))).le
    · exact hd
  obtain ⟨Su,hp,hL,hU,he,hm⟩ := exists_setup (δ := δ) (3*n) (n^2/b.H) b.K (by rw [← ndef]; omega) (by omega)
  rw [← ndef] at he hm
  have hu := b.room hn hU
  have g := Dmax_mono (δ := δ) hL
  have ln : 10000*Su.L ≤ n^2 := by
    have h1 := Nat.le_mul_of_pos_left (Su.L+3*n) (show 0 < b.I*b.J+5 by omega)
    omega
  have low : B.card ≤ Su.m := by
    have h := hb' Su.v (by have := Su.hv; omega)
    exact h.ge.trans (card_le_card (img_mono (subset_univ B) _))
  have hne := Nat.mul_le_mul_right Su.e hK
  have hlen : 10000*(2*Su.P + Su.B + b.I*(b.J*Su.B) + Su.L) ≤ n^2 := by
    simp only [Setup.B,hp]
    nlinarith only [hu, Nat.zero_le Su.L, Nat.zero_le n]
  have floorroom : 2491*n^2/10000 + 2*Su.P + Su.B + b.I*(b.J*Su.B) + Su.L ≤
      2492*n^2/10000 := by omega
  have bigsq : 1000000 ≤ n^2 := by nlinarith
  exact quarter Su hsc hsync S ndef nn hs hs' (by omega : 498*n^2 ≤ 2000*(2491*n^2/10000))
    (by omega) (by omega) (by omega) (by omega) b.hj b.hi floorroom

lemma Fast.step [Nonempty Q] {k p r : ℕ} (fast : Fast δ k p) (hsync : Synchronizing δ)
    (hr : r+2 ≤ Fintype.card Q)
    (hk : k*Fintype.card Q ≤ 10000*(Fintype.card Q-r)) :
    10000 * (lam δ (r+1)-lam δ r) ≤ p*Fintype.card Q^2 := by
  by_cases h : lam δ r < lam δ (r+1)
  · obtain ⟨w,l,d⟩ := lam_spec (δ := δ) hsync (show r ≤ Fintype.card Q-1 by omega)
    have t := defi_eq_of_lt hsync (by omega) h l d
    have a := card_img_add_defi (δ := δ) w
    obtain ⟨v,g,e⟩ := fast (img δ univ w) (by omega)
    have := lam_succ_le (w' := v) d e
    omega
  · omega
end Cerny.Faster
