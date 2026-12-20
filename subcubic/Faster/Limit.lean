import Faster.Subcubic
open Filter Topology Finset
namespace Cerny.Bridge
universe u w
variable {Q : Type u} {α : Type w} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

omit [Fintype Q] [DecidableEq Q] in
lemma rt_le {v : List α} (hv : IsReset δ v) : rt δ ≤ v.length := by
  classical
  have h : ∃ ℓ, ∃ w : List α, w.length = ℓ ∧ IsReset δ w := ⟨_,v,rfl,hv⟩
  unfold rt
  rw [dite_eq_left h]
  exact Nat.find_min' h ⟨v,rfl,hv⟩

theorem subcubic (A : AutSeq.{w}) (big : Tendsto A.n atTop atTop)
    (p : ℕ) (hp : 1 ≤ p) (stable : Stable A p) :
    Tendsto (fun m => (rt (A.δ m) : ℝ)/(A.n m : ℝ)^3) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have kp : (0:ℝ) < k := lt_trans (by positivity) hk
  have ke := (div_lt_iff₀ he).mp hk
  have ep := eventual_bound A big p hp stable k (by exact_mod_cast kp)
  filter_upwards [ep,big.eventually (eventually_ge_atTop 1)] with m h hn
  obtain ⟨v,hv,cost⟩ := h
  have np : (0:ℝ) < A.n m := by exact_mod_cast hn
  have r : (k:ℝ) * rt (A.δ m) ≤ (A.n m : ℝ)^3 := by
    exact_mod_cast (Nat.mul_le_mul_left k (rt_le hv)).trans cost
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ kp.le
  nlinarith only [r,mul_lt_mul_of_pos_right ke (show (0:ℝ)<(A.n m:ℝ)^3 by positivity)]

/-- Enough to check the distinct images of single letters. Arbitrarily
many letters may share each image. -/
def Letters (δ : Q → α → Q) (p d h : ℕ) :=
  ∃ a : Fin p → α, (∀ j, h * (Dmax δ (2*d) - defi δ [a j]) ≤ Fintype.card Q) ∧
    ∀ x : α, ∃ j, img δ univ [x] ⊆ img δ univ [a j]

lemma letter_cover {p d h : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) (hl : Letters δ p d h) :
    Cover δ p d h := by
  obtain ⟨a,loss,sub⟩ := hl
  let i : Fin p := ⟨0,hp⟩
  refine ⟨[a i],hd,fun j => [a j],fun j => ⟨hd,loss j⟩,?_⟩
  intro w
  induction w using List.reverseRecOn with
  | nil => exact ⟨i,by simp⟩
  | append_singleton u x _ =>
    obtain ⟨j,hj⟩ := sub x
    refine ⟨j,?_⟩
    rw [← List.append_assoc,img_append]
    exact (img_mono (subset_univ _) _).trans hj

theorem letter_subcubic (A : AutSeq.{w}) (big : Tendsto A.n atTop atTop)
    (p : ℕ) (hp : 1 ≤ p)
    (stable : ∀ h : ℕ, 1 ≤ h → ∃ g ≥ h,
      ∀ᶠ m in atTop, Letters (A.δ m) p (time (A.n m) g) h) :
    Tendsto (fun m => (rt (A.δ m) : ℝ)/(A.n m : ℝ)^3) atTop (𝓝 0) := by
  apply subcubic A big p hp
  intro h hh
  obtain ⟨g,hg,step⟩ := stable h hh
  refine ⟨g,hg,?_⟩
  filter_upwards [step,big.eventually (eventually_ge_atTop g)] with m hm hn
  exact letter_cover hp ((hh.trans hg).trans (hn.trans (time_large (hh.trans hg) hn))) hm
end Cerny.Bridge
