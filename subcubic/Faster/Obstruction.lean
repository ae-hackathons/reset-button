import Faster.Plan
open Finset
namespace Cerny.Bridge
universe u w

/-- Exclude a large hard set, or locate a large reachable image with
very low internal degree at a quadratic time. All scales are fixed
before the machine, including its alphabet, is chosen. -/
theorem obstruction (k : ℕ) (hk : 1 ≤ k) (g : ℕ → ℕ) (hg : ∀ i, 1 ≤ g i) :
    ∃ b ≥ k, ∀ {Q : Type u} {α : Type w} [Fintype Q] [DecidableEq Q]
      (δ : Q → α → Q), StronglyConnected δ → b ≤ Fintype.card Q →
      (∀ A : Finset Q, Fintype.card Q ≤ k*A.card →
        ∃ w : List α, w.length ≤ 2*time (Fintype.card Q) k ∧ (img δ A w).card < A.card) ∨
      (∃ i, k ≤ i ∧ i ≤ b ∧ Sparse δ k i (g i)) := by
  obtain ⟨b,hb,h⟩ := plan.{u,w} k hk g hg (2*k+1) k hk
  refine ⟨b,hb,?_⟩
  intro Q α _ _ δ hsc hn
  by_cases obs : ∃ i, k ≤ i ∧ i ≤ b ∧ Sparse δ k i (g i)
  · exact .inr obs
  left
  intro A ha
  by_contra! bad
  obtain ⟨v,_,_,hw⟩ := (h δ A hsc hn ha (fun w hw =>
    le_antisymm (card_img_le _ _) (bad w hw))).resolve_left obs
  have m := Nat.mul_le_mul_left (2*k)
    (card_le_univ (W δ (img δ univ v) (img δ A v) (time (Fintype.card Q) k)))
  rw [add_mul,one_mul] at hw
  omega

def Short {Q : Type u} {α : Type w} [Fintype Q] (δ : Q → α → Q) (k : ℕ) :=
  ∃ w : List α, IsReset δ w ∧ k*w.length ≤ Fintype.card Q ^ 3

theorem cheap {Q : Type u} {α : Type w} [Fintype Q] [DecidableEq Q]
    {δ : Q → α → Q} (hsync : Synchronizing δ) {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card Q)
    (h : ∀ A : Finset Q, Fintype.card Q ≤ (8*k)*A.card →
      ∃ w : List α, w.length ≤ 2*time (Fintype.card Q) (8*k) ∧ (img δ A w).card < A.card) :
    Short δ k := by
  set n := Fintype.card Q
  have pos : 0 < 8*k := by omega
  have : Nonempty Q := Fintype.card_pos_iff.mp hn
  have bound := lam_bound hsync (n/(8*k)) (2*time n (8*k)) (by
    intro A ha
    have g := Nat.lt_mul_div_succ n pos
    apply h
    exact g.le.trans (Nat.mul_le_mul_left _ ha))
  obtain ⟨w,hw,eq⟩ := reset_of_lam hsync
  refine ⟨w,hw,?_⟩
  rw [eq]
  have ht := Nat.mul_div_le (n^2) (8*k)
  have hh := Nat.mul_div_le n (8*k)
  unfold time at bound
  nlinarith only [Nat.mul_le_mul_left (8*k) bound,Nat.mul_le_mul_right n ht,
    Nat.mul_le_mul_right (n^2) hh,Nat.zero_le (n^3)]

/-- A necessary condition for any sequence of cubic counterexamples. -/
theorem reset_or_sparse (k : ℕ) (hk : 1 ≤ k) (g : ℕ → ℕ) (hg : ∀ i, 1 ≤ g i) :
    ∃ b ≥ 8*k, ∀ {Q : Type u} {α : Type w} [Fintype Q] [DecidableEq Q]
      (δ : Q → α → Q), StronglyConnected δ → Synchronizing δ → b ≤ Fintype.card Q →
      Short δ k ∨ (∃ i, 8*k ≤ i ∧ i ≤ b ∧ Sparse δ (8*k) i (g i)) := by
  obtain ⟨b,hb,h⟩ := obstruction.{u,w} (8*k) (by omega) g hg
  refine ⟨b,hb,?_⟩
  intro Q α _ _ δ sc sy hn
  exact (h δ sc hn).imp_left (cheap sy hk (by omega))

end Cerny.Bridge
