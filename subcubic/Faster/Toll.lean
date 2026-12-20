import Faster.Levels
open Finset Filter Topology
namespace Cerny.Bridge
open scoped Classical
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

/-- A single reachable set resists every possible batch of losses. -/
def Toll (δ : Q → α → Q) (T : ℕ) (S : Finset Q) : Prop :=
  ∀ w : List α, (img δ S w).card < S.card →
    T * (S.card - (img δ S w).card) < w.length

noncomputable def ranks (δ : Q → α → Q) (T : ℕ) :=
  (Icc 2 (Fintype.card Q)).filter fun r =>
    ∃ w : List α, (img δ univ w).card = r ∧ Toll δ T (img δ univ w)

lemma charge (sy : Synchronizing δ) (T : ℕ) (p : List α) :
    ∃ w : List α, (img δ (img δ univ p) w).card ≤ 1 ∧
      2*w.length ≤ 2*T*(img δ univ p).card +
        Fintype.card Q^2 * ((ranks δ T).filter (· ≤ (img δ univ p).card)).card := by
  let n := Fintype.card Q
  let S := img δ univ p
  by_cases low : S.card ≤ 1
  · exact ⟨[], by simpa using low, Nat.zero_le _⟩
  have step : ∃ u : List α, (img δ S u).card < S.card ∧
      2*u.length ≤ 2*T*(S.card - (img δ S u).card) +
        n^2 * (((ranks δ T).filter (· ≤ S.card)).card -
          ((ranks δ T).filter (· ≤ (img δ S u).card)).card) := by
    by_cases h : Toll δ T S
    · obtain ⟨u,uc,dec⟩ := compress_le_choose δ sy S (by omega)
      have strict : ((ranks δ T).filter (· ≤ (img δ S u).card)).card <
          ((ranks δ T).filter (· ≤ S.card)).card := by
        apply card_lt_card
        constructor
        · intro j hj
          obtain ⟨a,b⟩ := mem_filter.mp hj
          exact mem_filter.mpr ⟨a,by omega⟩
        · intro rev
          have mem : S.card ∈ ranks δ T := mem_filter.mpr
            ⟨mem_Icc.mpr ⟨by omega,card_le_univ _⟩,p,rfl,h⟩
          exact dec.not_ge (mem_filter.mp (rev (mem_filter.mpr ⟨mem,le_rfl⟩))).2
      refine ⟨u,dec,uc.trans ?_⟩
      apply le_add_left
      apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt strict))
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    · unfold Toll at h
      push Not at h
      obtain ⟨u,dec,c⟩ := h
      exact ⟨u,dec,le_add_right (by rw [mul_assoc];exact Nat.mul_le_mul_left 2 c)⟩
  obtain ⟨u,dec,c⟩ := step
  have recdec : (img δ univ (p++u)).card < (img δ univ p).card := by rw [img_append];exact dec
  obtain ⟨w,hw,cw⟩ := charge sy T (p++u)
  rw [img_append] at hw cw
  refine ⟨u++w,by rw [img_append];exact hw,?_⟩
  have mono : ((ranks δ T).filter (· ≤ (img δ S u).card)).card ≤
      ((ranks δ T).filter (· ≤ S.card)).card := by
    apply card_le_card
    intro j hj
    obtain ⟨a,b⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨a,by omega⟩
  rw [Nat.mul_sub,Nat.mul_sub] at c
  rw [List.length_append]
  change 2*(u.length+w.length) ≤ 2*T*S.card + n^2*((ranks δ T).filter (· ≤ S.card)).card
  change 2*w.length ≤ 2*T*(img δ S u).card + n^2*((ranks δ T).filter (· ≤ (img δ S u).card)).card at cw
  have a := Nat.mul_le_mul_left (2*T) dec.le
  have b := Nat.mul_le_mul_left (n^2) mono
  omega
termination_by (img δ univ p).card

theorem many_ranks {k : ℕ} (_hk : 1 ≤ k) (sy : Synchronizing δ) (bad : ¬ Short δ k) :
    Fintype.card Q < k * (ranks δ (time (Fintype.card Q) (2*k))).card := by
  set n := Fintype.card Q
  let T := time n (2*k)
  obtain ⟨w,hw,c⟩ := charge sy T []
  simp only [img_nil,card_univ] at hw c
  have reset : IsReset δ w := by
    intro x y
    exact card_le_one.mp hw _ (run_mem_img (mem_univ x) _) _ (run_mem_img (mem_univ y) _)
  have lt : n^3 < k*w.length := lt_of_not_ge (fun h => bad ⟨w,reset,h⟩)
  have upper : 2*w.length ≤ 2*T*n + n^2*(ranks δ T).card :=
    c.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_filter_le _ _)) _)
  have ct : T * (2*k) ≤ n^2 := Nat.div_mul_le_self _ _
  by_contra! small
  change k*(ranks δ T).card ≤ n at small
  nlinarith only [lt,Nat.mul_le_mul_left k upper,Nat.mul_le_mul_right n ct,
    Nat.mul_le_mul_left (n^2) small]
end Cerny.Bridge
