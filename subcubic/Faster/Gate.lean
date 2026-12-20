import Faster.Toll
open Finset Filter Topology
namespace Cerny.Bridge
open scoped Classical
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

def AtLevel (δ : Q → α → Q) (d : ℕ) (e : Q × Q) :=
  Mergeable δ d e.1 e.2 ∧ ¬ Mergeable δ (d-1) e.1 e.2

noncomputable def gates (δ : Q → α → Q) (d : ℕ) :=
  (univ : Finset (Q × Q)).filter (AtLevel δ d)

theorem narrow_gap {i s n : ℕ} (hn : n = Fintype.card Q) (hi : 1 ≤ i)
    (hs : s = time n (2*i)) (nb : 2*i ≤ n) (δ : Q → α → Q)
    (B : Finset ℕ) (small : 4*B.card ≤ s) :
    ∃ d ∈ Icc (s/2+1) s \ B, (gates δ d).card ≤ 16*i := by
  have dis : ∀ d ∈ Icc (s/2+1) s, ∀ d' ∈ Icc (s/2+1) s, d ≠ d' →
      Disjoint (gates δ d) (gates δ d') := by
    intro d _ d' _ ne
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨a,b⟩ := (mem_filter.mp he).2
    obtain ⟨x,y⟩ := (mem_filter.mp he').2
    rcases lt_or_gt_of_ne ne with h|h
    · exact y (a.mono (by omega))
    · exact b (x.mono (by omega))
  let J := Icc (s/2+1) s \ B
  have cap : ∑ d ∈ J, (gates δ d).card ≤ n^2 := by
    rw [← card_biUnion (show Set.PairwiseDisjoint (J : Set ℕ) (gates δ) from
      fun d hd d' hd' ne => dis d (mem_sdiff.mp hd).1 d' (mem_sdiff.mp hd').1 ne)]
    simpa [hn,sq] using card_le_univ (J.biUnion (gates δ))
  have js : s ≤ 4*J.card := by
    have low : (Icc (s/2+1) s).card ≤ J.card+B.card := card_le_card_sdiff_add_card
    rw [Nat.card_Icc] at low
    omega
  have st : n^2 < 2*i*(s+1) := by rw [hs];exact Nat.lt_mul_div_succ _ (by omega)
  have sp : 1 ≤ s := by rw [hs];exact le_trans (by omega) (time_large (by omega) nb)
  by_contra! bad
  have lb : ∑ _ ∈ J, 16*i ≤ ∑ d ∈ J, (gates δ d).card :=
    sum_le_sum (fun d hd => (bad d hd).le)
  rw [sum_const,smul_eq_mul] at lb
  nlinarith only [st,lb,cap,Nat.mul_le_mul_left (2*i) (show s+1 ≤ 8*J.card by omega)]

/-- The pair can be placed in a reachable set whose very first possible
loss takes d steps. The trip there, including the last d steps, costs ≤ n². -/
def Route (δ : Q → α → Q) (d : ℕ) (e : Q × Q) (X : Finset Q) :=
  ∃ z : List α, z.length + d ≤ Fintype.card Q^2 ∧
    (img δ X z).card = X.card ∧ Hard δ (img δ X z) (d-1) ∧
    e.1 ∈ img δ X z ∧ e.2 ∈ img δ X z

lemma find_gate {X : Finset Q} {d : ℕ} (sy : Synchronizing δ)
    (sz : 2 ≤ X.card) (dp : 1 ≤ d) (h : Hard δ X d) :
    ∃ e ∈ gates δ d, Route δ d e X := by
  obtain ⟨u,uc,dec⟩ := compress_le_choose δ sy X sz
  obtain ⟨τ,mn,⟨w,l,c⟩,_⟩ := exists_chain δ X ⟨u,dec⟩
  have big : d < τ := by
    by_contra! b
    exact (ne_of_lt c) (h w (by omega))
  have small : τ ≤ Fintype.card Q^2 := by
    have tu : τ ≤ u.length := le_of_not_gt fun bad => (ne_of_lt dec) (mn u bad)
    have a := Nat.mul_le_mul_left (Fintype.card Q) (Nat.sub_le (Fintype.card Q) 1)
    rw [sq];omega
  let z := w.take (τ-d)
  let y := w.drop (τ-d)
  have lz : z.length = τ-d := by simp [z,l]
  have ly : y.length = d := by simp [y,l];omega
  have c1 : (img δ X z).card = X.card := mn z (by omega)
  have c2 : Hard δ (img δ X z) (d-1) := by
    intro a ha
    rw [← img_append,c1]
    apply mn
    rw [List.length_append];omega
  have neq : (img δ (img δ X z) y).card ≠ (img δ X z).card := by
    rw [← img_append,c1,show z++y=w from List.take_append_drop _ _]
    exact ne_of_lt c
  rw [Ne,card_img_eq_iff] at neq
  push Not at neq
  obtain ⟨p,hp,q,hq,e,ne⟩ := neq
  refine ⟨(p,q),mem_filter.mpr ⟨mem_univ _,⟨y,ly.le,e⟩,?_⟩,z,by omega,c1,c2,hp,hq⟩
  rintro ⟨a,ha,he⟩
  exact ne (card_img_eq_iff.mp (c2 a ha) p hp q hq he)
end Cerny.Bridge
