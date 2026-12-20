import Faster.Limit
open Finset Filter Topology
namespace Cerny.Bridge
universe w

/-- At a fixed positive fraction of quadratic time, an arbitrarily short
prefix leaves a large set on which every vertex has small fast degree.
The estimate survives arbitrary continuations of half that time. -/
def Thin (A : AutSeq.{w}) (k i h m : ℕ) :=
  let n := A.n m
  let δ := A.δ m
  ∃ v : List (A.α m), v.length ≤ time n h ∧ n ≤ k*(img δ univ v).card ∧
    ∀ u : List (A.α m), u.length ≤ time n (2*i) →
      h * M δ (img δ univ (v++u)) (time n (2*i)) < n

lemma thin_of_sparse (A : AutSeq.{w}) {k i h m : ℕ} (hi : 1 ≤ i)
    (s : Sparse (A.δ m) k i h) : Thin A k i h m := by
  obtain ⟨v,l,r,d⟩ := s
  refine ⟨v,l,r,?_⟩
  intro u hu
  rw [img_append]
  have t := time_scale (A.n m) (d:=2) hi (le_of_eq (mul_comm i 2))
  have add : u.length + time (A.n m) (2*i) ≤ time (A.n m) i := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_left h (inside add)) d

/-- The order of quantifiers matters. The time denominator i stays
fixed as the rank and degree tolerances are tightened. -/
theorem fixed_scale (A : AutSeq.{w}) (big : Tendsto A.n atTop atTop)
    (k : ℕ) (hk : 1 ≤ k) (bad : ∃ᶠ m in atTop, ¬ Short (A.δ m) k) :
    ∃ i ≥ 8*k, ∀ h : ℕ, 1 ≤ h →
      ∃ᶠ m in atTop, ¬ Short (A.δ m) k ∧ Thin A (8*k) i h m := by
  by_contra! contra
  have ex (i : ℕ) : ∃ h ≥ 1, ∀ᶠ m in atTop, 8*k ≤ i →
      ¬ Short (A.δ m) k → ¬ Thin A (8*k) i h m := by
    by_cases hi : 8*k ≤ i
    · obtain ⟨h,hp,hh⟩ := contra i hi
      refine ⟨h,hp,?_⟩
      filter_upwards [hh] with m hm
      intro _ x y
      exact hm x y
    · exact ⟨1,le_rfl,Eventually.of_forall (fun _ ht => (hi ht).elim)⟩
  choose g pos ev using ex
  obtain ⟨b,_,out⟩ := reset_or_sparse.{0,w} k hk g pos
  have all : ∀ᶠ m in atTop, ∀ i ∈ Icc (8*k) b, 8*k ≤ i →
      ¬ Short (A.δ m) k → ¬ Thin A (8*k) i (g i) m :=
    (eventually_all_finset _).mpr (fun i _ => ev i)
  obtain ⟨m,slow,cap,hn⟩ := (bad.and_eventually (all.and
    (big.eventually (eventually_ge_atTop b)))).exists
  obtain ⟨i,l,r,s⟩ := (out _ (A.sc m) (A.sync m) hn).resolve_left slow
  exact cap i (mem_Icc.mpr ⟨l,r⟩) l slow (thin_of_sparse A (by omega) s)

lemma rate_of_short (A : AutSeq.{w}) (big : Tendsto A.n atTop atTop)
    (short : ∀ k : ℕ, 1 ≤ k → ∀ᶠ m in atTop, Short (A.δ m) k) :
    Tendsto (fun m => (rt (A.δ m) : ℝ)/(A.n m : ℝ)^3) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have kp : (0:ℝ) < k := lt_trans (by positivity) hk
  have ke := (div_lt_iff₀ he).mp hk
  have ep := short k (by exact_mod_cast kp)
  filter_upwards [ep,big.eventually (eventually_ge_atTop 1)] with m h hn
  obtain ⟨v,hv,cost⟩ := h
  have np : (0:ℝ) < A.n m := by exact_mod_cast hn
  have r : (k:ℝ) * rt (A.δ m) ≤ (A.n m : ℝ)^3 := by
    exact_mod_cast (Nat.mul_le_mul_left k (rt_le hv)).trans cost
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ kp.le
  nlinarith only [r,mul_lt_mul_of_pos_right ke (show (0:ℝ)<(A.n m:ℝ)^3 by positivity)]


/-- Necessary obstruction to subcubic reset, with no cover hypothesis. -/
theorem obstruction_to_subcubic (A : AutSeq.{w}) (big : Tendsto A.n atTop atTop)
    (fail : ¬ Tendsto (fun m => (rt (A.δ m) : ℝ)/(A.n m : ℝ)^3) atTop (𝓝 0)) :
    ∃ k ≥ 1, ∃ i ≥ 8*k, ∀ h : ℕ, 1 ≤ h →
      ∃ᶠ m in atTop, ¬ Short (A.δ m) k ∧ Thin A (8*k) i h m := by
  have hn := mt (rate_of_short A big) fail
  push Not at hn
  obtain ⟨k,hk,bad⟩ := hn
  exact ⟨k,hk,fixed_scale A big k hk bad⟩
end Cerny.Bridge
