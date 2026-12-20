import Faster.Universal
open Finset Filter Topology
namespace Cerny.Bridge
open scoped Classical
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

def ExactTime (δ : Q → α → Q) (X : Finset Q) (d : ℕ) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, Mergeable δ d x y ∧ ¬ Mergeable δ (d-1) x y

noncomputable def spectrum (δ : Q → α → Q) (X : Finset Q) (s : ℕ) :=
  (Icc 1 s).filter (ExactTime δ X)

lemma level_bound (X : Finset Q) (s : ℕ) :
    (spectrum δ X s).card ≤ Fintype.card Q * M δ X s := by
  have key : ∀ d ∈ spectrum δ X s, ∃ e ∈ pairsE δ s X,
      Mergeable δ d e.1 e.2 ∧ ¬Mergeable δ (d-1) e.1 e.2 := by
    intro d hd
    obtain ⟨a,x,hx,y,hy,m,b⟩ := mem_filter.mp hd
    have ne : x ≠ y := by
      intro eq
      subst y
      exact b ⟨[],Nat.zero_le _,rfl⟩
    exact ⟨(x,y),mem_pairsE.mpr ⟨⟨hx,hy⟩,ne,m.mono (mem_Icc.mp a).2⟩,m,b⟩
  rcases (spectrum δ X s).eq_empty_or_nonempty with no|⟨d,hd⟩
  · simp [no]
  obtain ⟨e,_⟩ := key d hd
  let : Nonempty (Q × Q) := ⟨e⟩
  choose! f mem hit miss using key
  refine le_trans (card_le_card_of_injOn f (fun d h => mem d h) ?_) (pairs_bound X s)
  intro a ha b hb eq
  have h : f a = f b := eq
  rcases lt_trichotomy a b with l|l|l
  · have m := hit a ha
    rw [h] at m
    exact (miss b hb (m.mono (by omega))).elim
  · exact l
  · have m := hit b hb
    rw [← h] at m
    exact (miss a ha (m.mono (by omega))).elim

theorem all_levels {R : Finset Q} {s b : ℕ} (sy : Synchronizing δ)
    (hard : ∃ A : Finset Q, A ⊆ R ∧ 2 ≤ A.card ∧ b ≤ A.card ∧ Hard δ A s) :
    ∀ d ∈ Icc 1 s, ∃ z : List α, b ≤ (img δ R z).card ∧ ExactTime δ (img δ R z) d := by
  obtain ⟨A,sub,ha,hb,h⟩ := hard
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (by omega : 1 < A.card)
  obtain ⟨w,hw⟩ := sy
  obtain ⟨τ,_,⟨u,l,c⟩,⟨C⟩⟩ := exists_chain δ A
    ⟨w,card_img_lt_of_ne hp hq ne (hw p q)⟩
  have st : s ≤ τ := by
    by_contra! bad
    exact (ne_of_lt c) (h u (by omega))
  intro d hd
  obtain ⟨lo,hi⟩ := mem_Icc.mp hd
  have t : τ-d < τ := by omega
  have sub' : C.sets (τ-d) ⊆ img δ R (C.word (τ-d)) := by
    rw [C.sets_eq];exact img_mono sub _
  have rank := hb.trans ((C.card_sets _ t).ge.trans (card_le_card sub'))
  refine ⟨C.word (τ-d),rank,_,sub' (C.mem1 _ t),_,sub' (C.mem2 _ t),?_⟩
  have a := C.merge _ t
  have b := C.nomerge _ t
  rw [show τ-(τ-d) = d by omega] at a b
  exact ⟨a,b⟩

/-- The two parts refer to the very same set R and the same time s.
Every short continuation has few exact times. Starting afresh from
any such continuation, every time is still attainable at large rank. -/
def Escape (δ : Q → α → Q) (k i h : ℕ) :=
  let n := Fintype.card Q
  let s := time n (2*i)
  ∃ v : List α, v.length ≤ time n h ∧
    ∀ u : List α, u.length ≤ s →
      let X := img δ univ (v++u)
      h * (spectrum δ X s).card < s ∧
      ∀ d ∈ Icc 1 s, ∃ z : List α, n ≤ k*(img δ X z).card ∧ ExactTime δ (img δ X z) d

theorem escape_of_thin (A : AutSeq.{0}) {m k i h H : ℕ} (hk : 1 ≤ k) (hi : 8*k ≤ i)
    (hh : 1 ≤ h) (hH : 4*i*h ≤ H) (big : 2*i ≤ A.n m)
    (bad : ¬ Short (A.δ m) k) (thin : Thin A (8*k) i H m) :
    Escape (A.δ m) (8*k) i h := by
  let n := A.n m
  let s := time n (2*i)
  have pos : 0 < n := by unfold n;omega
  have m1 : 4*i ≤ H := (Nat.le_mul_of_pos_right _ hh).trans hH
  have m2 : h ≤ H := (Nat.le_mul_of_pos_left _ (by omega : 0 < 4*i)).trans hH
  obtain ⟨v,hv,_,md⟩ := thin
  have hin := mt (cheap (A.sync m) hk pos) bad
  push Not at hin
  obtain ⟨B,sz,hard⟩ := hin
  have sz' : n ≤ 8*k*B.card := sz
  have b2 : 2 ≤ B.card := by
    by_contra! q
    have := Nat.mul_le_mul_left (8*k) (show B.card ≤ 1 by omega)
    unfold n at sz'
    omega
  refine ⟨v,hv.trans (time_anti _ hh m2),?_⟩
  intro u hu
  let X := img (A.δ m) univ (v++u)
  change u.length ≤ s at hu
  constructor
  · let D := M (A.δ m) X s
    have lt : 4*i*h * D < n := lt_of_le_of_lt (Nat.mul_le_mul_right D hH) (md u hu)
    have cap : (spectrum (A.δ m) X s).card ≤ n*D := level_bound X s
    have sn : n ≤ s := time_large (by omega) big
    have st : n^2 < 2*i*(s+1) := Nat.lt_mul_div_succ _ (by omega)
    have w := Nat.mul_le_mul_left (2*i) (show s+1 ≤ 2*s by omega)
    have hl : h * (spectrum (A.δ m) X s).card < s := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le (4*i))
      nlinarith only [st,w,Nat.mul_le_mul_left (4*i*h) cap,Nat.mul_lt_mul_of_pos_left lt pos]
    exact hl
  · intro d hd
    let Y := img (A.δ m) B (v++u)
    have a : v.length ≤ time n i := hv.trans (time_anti _ (by omega) (by omega))
    have b := time_scale n (d:=2) (by omega : 0 < i) (le_of_eq (mul_comm i 2))
    have c := time_anti n (by omega : 0 < 8*k) hi
    have cost : (v++u).length+s ≤ 2*time n (8*k) := by
      change s*2 ≤ _ at b
      rw [List.length_append];omega
    have eq : Y.card = B.card := le_antisymm (card_img_le _ _) (hard _ (by
      change (v++u).length ≤ 2*time n (8*k);omega))
    have keep : Hard (A.δ m) Y s := by
      intro w hw
      unfold Y
      rw [← img_append,show (img (A.δ m) B (v++u)).card = B.card from eq]
      exact le_antisymm (card_img_le _ _) (hard _ (by
        change ((v++u)++w).length ≤ 2*time n (8*k)
        rw [List.length_append];omega))
    obtain ⟨z,rank,hit⟩ := all_levels (R:=X) (s:=s) (b:=B.card) (A.sync m)
      ⟨Y,img_mono (subset_univ _) _,by omega,eq.ge,keep⟩ d hd
    exact ⟨z,sz.trans (Nat.mul_le_mul_left _ rank),hit⟩

theorem global_escape (fail : ¬ Universal) :
    ∃ (A : AutSeq.{0}) (k i : ℕ), Tendsto A.n atTop atTop ∧ 1 ≤ k ∧ 8*k ≤ i ∧
      (∀ m, ¬ Short (A.δ m) k) ∧
      ∀ h : ℕ, 1 ≤ h → ∃ᶠ m in atTop, Escape (A.δ m) (8*k) i h := by
  obtain ⟨A,k,i,big,hk,hi,slow,thin⟩ := global_obstruction fail
  refine ⟨A,k,i,big,hk,hi,slow,?_⟩
  intro h hh
  have pos : 1 ≤ 4*i*h := Nat.mul_pos (by omega) hh
  apply ((thin _ pos).and_eventually (big.eventually (eventually_ge_atTop (2*i)))).mono
  intro m hm
  exact escape_of_thin A hk hi hh le_rfl hm.2 (slow m) hm.1
end Cerny.Bridge
