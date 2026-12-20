import Faster.Gate
open Finset Filter Topology
namespace Cerny.Bridge
open scoped Classical

/-- A target that can be eliminated cheaply stays eliminated under
further inputs. Try all targets, charging once per elimination. -/
lemma persistent {α β : Type*} (E : Finset β) (L : ℕ) (P : β → List α → Prop)
    (mono : ∀ e u v, P e (u++v) → P e u)
    (alive : ∀ w : List α, w.length ≤ E.card*L → ∃ e ∈ E, P e w) :
    ∃ e ∈ E, ∃ p : List α, p.length ≤ E.card*L ∧
      ∀ u : List α, u.length ≤ L → P e (p++u) := by
  by_contra! kill
  have aux : ∀ F : Finset β, F ⊆ E → ∃ w : List α, w.length ≤ F.card*L ∧
      ∀ e ∈ F, ¬P e w := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨[],by simp,by simp⟩
    | @insert e F ne ih =>
      intro sub
      have le := (insert_subset_iff.mp sub).2
      obtain ⟨p,hp,no⟩ := ih le
      obtain ⟨u,hu,fail⟩ := kill e (insert_subset_iff.mp sub).1 p
        (hp.trans (Nat.mul_le_mul_right _ (card_le_card le)))
      refine ⟨p++u,?_,?_⟩
      · rw [List.length_append,card_insert_of_notMem ne,add_mul,one_mul];omega
      · intro x hx
        rcases mem_insert.mp hx with rfl|h
        · exact fail
        · exact fun g => no x h (mono x p u g)
  obtain ⟨w,hw,no⟩ := aux E (Subset.refl _)
  obtain ⟨e,he,yes⟩ := alive w hw
  exact no e he yes

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

/-- A prefix w can be extended to an image of the same size containing
the prescribed pair, with no easier pair and with a global time budget. -/
def Via (δ : Q → α → Q) (T d r : ℕ) (e : Q × Q) (w : List α) :=
  ∃ a z : List α, (img δ univ a).card = r ∧ Toll δ T (img δ univ a) ∧
    (w++z).length + d ≤ 2*Fintype.card Q^2 ∧
    let Y := img δ (img δ univ a) (w++z)
    Y.card = r ∧ Hard δ Y (d-1) ∧ e.1 ∈ Y ∧ e.2 ∈ Y

noncomputable def support (δ : Q → α → Q) (T d : ℕ) (e : Q × Q) (w : List α) :=
  (ranks δ T).filter fun r => Via δ T d r e w

lemma support_anti (T d : ℕ) (e : Q × Q) (u v : List α) :
    support δ T d e (u++v) ⊆ support δ T d e u := by
  intro r hr
  obtain ⟨mem,a,z,c,t,l,y⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨mem,a,v++z,c,t,by rw [← List.append_assoc];exact l,
    by rw [← List.append_assoc];exact y⟩

omit [Fintype Q] in
lemma Toll.keep {S : Finset Q} {T : ℕ} (t : Toll δ T S) : Hard δ S T := by
  intro w hw
  apply le_antisymm (card_img_le _ _)
  by_contra! h
  exact (t w h).not_ge (hw.trans (Nat.le_mul_of_pos_right T (Nat.sub_pos_of_lt h)))

theorem covered {T d : ℕ} (sy : Synchronizing δ) (dp : 1 ≤ d)
    (cap : T ≤ Fintype.card Q^2) (w : List α) (l : w.length + d ≤ T) :
    ranks δ T ⊆ (gates δ d).biUnion (fun e => support δ T d e w) := by
  intro r hr
  obtain ⟨mem,a,c,t⟩ := mem_filter.mp hr
  let S := img δ univ a
  have eq : (img δ S w).card = r := (t.keep w (by omega)).trans c
  have h : Hard δ (img δ S w) d := by
    intro z hz
    rw [← img_append,eq]
    exact (t.keep (w++z) (by rw [List.length_append];omega)).trans c
  obtain ⟨e,he,z,lz,cz,hard,x,y⟩ := find_gate sy
    ((mem_Icc.mp mem).1.trans eq.ge) dp h
  refine mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨hr,a,z,c,t,?_,?_⟩⟩
  · rw [List.length_append];omega
  · simp only [img_append];exact ⟨cz.trans eq,hard,x,y⟩
end Cerny.Bridge
