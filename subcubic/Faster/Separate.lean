import Faster.Batch
open Finset
namespace Cerny.Bridge.Separation

abbrev Q := Fin 5
abbrev S := Finset Q
def a := false
def b := true
def δ (q : Q) (c : Bool) : Q :=
  if c then ![2,3,1,4,0] q else ![3,2,1,4,3] q
def X : S := {2,3}
def Y : S := {0,1,2,3}
def states : Fin 10 → S × S :=
  ![(X,Y),({1,4},{1,2,3,4}),({2,3},{1,2,3,4}),({0,3},{0,1,3,4}),
    ({1,4},{0,1,3,4}),({2,4},{0,2,3,4}),({0,3},{0,2,3,4}),
    ({0,1},{0,1,2,4}),({2,4},{0,1,2,4}),({0,1},Y)]
def next (i : Fin 10) (c : Bool) : Fin 10 :=
  if c then ![1,3,4,5,6,7,8,0,9,2] i else ![1,2,1,0,0,0,0,0,0,2] i

lemma step : ∀ (i : Fin 10) (c : Bool),
    (img δ (states i).2 [c]).card < 4 ∨
      (img δ (states i).1 [c],img δ (states i).2 [c]) = states (next i c) := by
  decide +kernel

lemma invariant (w : List Bool) :
    (img δ Y w).card < 4 ∨ ∃ i, (img δ X w,img δ Y w) = states i := by
  induction w using List.reverseRecOn with
  | nil => exact .inr ⟨0,by simp; rfl⟩
  | append_singleton w c ih =>
    rw [img_append,img_append]
    rcases ih with h|⟨i,hi⟩
    · exact .inl (lt_of_le_of_lt (card_img_le _ _) h)
    have p : img δ X w = (states i).1 := congrArg Prod.fst hi
    have q : img δ Y w = (states i).2 := congrArg Prod.snd hi
    rw [p,q]
    exact (step i c).imp_right (fun h => ⟨_,h⟩)

lemma separate (w : List Bool) (pres : (img δ Y w).card = Y.card) :
    ¬ (0 ∈ img δ X w ∧ 4 ∈ img δ X w) := by
  have cy : Y.card = 4 := by decide
  obtain ⟨i,hi⟩ := (invariant w).resolve_left (by omega)
  rw [show img δ X w = (states i).1 from congrArg Prod.fst hi]
  exact (show ∀ j, ¬ (0 ∈ (states j).1 ∧ 4 ∈ (states j).1) by decide +kernel) i

def audit (cost r : ℕ) (U : S) : ℕ → Bool
  | 0 => decide (2*(r-U.card) < cost ∨ r ≤ U.card)
  | t+1 => decide (2*(r-U.card) < cost ∨ r ≤ U.card) &&
      audit (cost+1) r (img δ U [a]) t && audit (cost+1) r (img δ U [b]) t

lemma audit_ok {U : S} {r t c : ℕ} (h : audit c r U t = true)
    (w : List Bool) (hw : w.length ≤ t) :
    2*(r-(img δ U w).card) < c+w.length ∨ r ≤ (img δ U w).card := by
  induction t generalizing U c w with
  | zero =>
    have nil : w = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [nil,audit] using h
  | succ t ih =>
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at h
    cases w with
    | nil => simpa using h.1.1
    | cons x w =>
      have hx : audit (c+1) r (img δ U [x]) t = true := by
        cases x
        · exact h.1.2
        · exact h.2
      have bnd := ih hx w (by simp at hw;omega)
      rw [← img_append,List.singleton_append] at bnd
      rw [List.length_cons]
      omega

lemma checked {U : S} (h : audit 0 U.card U (2*U.card) = true) : Toll δ 2 U := by
  intro w hw
  by_cases l : w.length ≤ 2*U.card
  · have := audit_ok h w l;omega
  · omega

theorem no_common_route :
    StronglyConnected δ ∧ Synchronizing δ ∧
    (∃ w, img δ univ w = X) ∧ (∃ w, img δ univ w = Y) ∧
    Toll δ 2 X ∧ Toll δ 2 Y ∧ (0,4) ∈ gates δ 1 ∧
    Route δ 1 (0,4) X ∧ Route δ 1 (0,4) Y ∧
    ¬ ∃ w, (img δ Y w).card = Y.card ∧ 0 ∈ img δ X w ∧ 4 ∈ img δ X w := by
  classical
  have zero (V : S) : Hard δ V 0 := by
    intro w l
    rw [List.length_eq_zero_iff.mp (by omega : w.length = 0),img_nil]
  refine ⟨?_,⟨[a,b,a,a,b,a,b,a],?_⟩,⟨[a,b,a,b,a],?_⟩,⟨[a,b,b,b,b],?_⟩,
    checked ?_,checked ?_,mem_filter.mpr ⟨mem_univ _,⟨[a],le_rfl,rfl⟩,?_⟩,
    ⟨[a,b,a,b],?_,?_,zero _,?_,?_⟩,⟨[a,b],?_,?_,zero _,?_,?_⟩,?_⟩
  · have cyc : ∀ x y : Q, ∃ t : Fin 5, run δ x (List.replicate t.val b) = y := by decide +kernel
    intro x y
    obtain ⟨t,ht⟩ := cyc x y
    exact ⟨_,ht⟩
  · unfold IsReset;decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro ⟨w,hw,e⟩
    rw [List.length_eq_zero_iff.mp (by omega : w.length = 0),run_nil,run_nil] at e
    exact (by decide : (0:Q) ≠ 4) e
  all_goals first | (rintro ⟨w,h,g⟩;exact separate w h g) | decide +kernel

end Cerny.Bridge.Separation
