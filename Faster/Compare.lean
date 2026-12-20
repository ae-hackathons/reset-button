import Faster.Outer
namespace Cerny.Faster
lemma clean_gap (b : Scale) {d : ℕ} (h : 1000000000000 * b.H ≤ 10^d) :
    1/(10:ℝ)^d ≤ b.fee := by
  have hp : 0 < b.H := lt_of_lt_of_le (by decide) b.big
  have hr : (0:ℝ) < b.H := by exact_mod_cast hp
  unfold Scale.fee
  have f (a d : ℕ) (e : 1000000000000*a ≤ 10^d) (p : (0:ℝ) < a) :
      1/(10:ℝ)^d ≤ 1/(1000000000000*(a:ℝ)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast e
  exact f b.H d h hr
end Cerny.Faster
