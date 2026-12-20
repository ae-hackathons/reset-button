import Faster.Explicit
import Faster.Compare
namespace Cerny.Faster
universe u
set_option exponentiation.threshold 300000
lemma gap : 1/(10:ℝ)^74000 ≤ saving :=
  clean_gap chosen (d := 74000) (by decide +kernel)

theorem decimal_bound :
    Filter.limsup (fun n : ℕ => (Rmax n : ℝ) / (n : ℝ)^3) Filter.atTop
      ≤ 1/8 - 1/(10:ℝ)^74000 :=
  explicit_bound.trans (sub_le_sub_left gap _)

theorem decimal_reset : ∃ N : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q]
    (α : Type u) (δ : Q → α → Q), Synchronizing δ → N ≤ Fintype.card Q →
      ∃ w : List α, IsReset δ w ∧ (w.length : ℝ) ≤
        (1/8 - 1/(10:ℝ)^74000) * (Fintype.card Q : ℝ)^3 := by
  obtain ⟨N,h⟩ := reset_bound.{u}
  refine ⟨N,?_⟩
  intro Q _ _ α δ hs hn
  obtain ⟨w,hw,hl⟩ := h Q α δ hs hn
  exact ⟨w,hw,hl.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left gap _) (show (0:ℝ) ≤ (Fintype.card Q:ℝ)^3 from pow_nonneg (Nat.cast_nonneg _) 3))⟩

end Cerny.Faster
