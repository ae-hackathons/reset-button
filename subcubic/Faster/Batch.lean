import Faster.Packing
open Finset Filter Topology
namespace Cerny.Bridge
open scoped Classical
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

def Bundle (δ : Q → α → Q) (b : ℕ) :=
  ∃ W : Finset (List α), (∀ w ∈ W, w.length ≤ Fintype.card Q^2) ∧
    b * W.card ≤ Fintype.card Q^2 ∧
    ∃ B : Finset (Q × Q), b * B.card ≤ Fintype.card Q^2 ∧
      ∀ x y : Q, x ≠ y → (x,y) ∉ B → ∃ w ∈ W, run δ x w = run δ y w

theorem bundle_bound {k : ℕ} (hk : 1 ≤ k) (nb : 2*k ≤ Fintype.card Q)
    (sy : Synchronizing δ) (bundle : Bundle δ (2*k^2*((8*k)^2+1))) : Short δ k := by
  by_contra slow
  obtain ⟨S,s2,sz,t⟩ := large_toll hk sy slow
  obtain ⟨W,l,limit,B,exc,cov⟩ := bundle
  have sub : S.offDiag ⊆ (W.biUnion (kills δ S)) ∪ B := by
    intro e he
    by_cases b : e ∈ B
    · exact mem_union_right _ b
    obtain ⟨w,hw,eq⟩ := cov e.1 e.2 (mem_offDiag.mp he).2.2 b
    exact mem_union_left _ (mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨he,eq⟩⟩)
  have ub : ∑ w ∈ W, (kills δ S w).card ≤ ∑ _ ∈ W, (8*k)^2 :=
    sum_le_sum (fun w hw => few_kills hk nb t w (l w hw))
  rw [sum_const,smul_eq_mul] at ub
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_biUnion_le.trans ub) _))
  rw [offDiag_card] at bound
  have lower : S.card^2 ≤ 2*(S.card*S.card-S.card) := by
    have : 2*S.card ≤ S.card*S.card := Nat.mul_le_mul_right _ s2
    rw [sq];omega
  have hi := Nat.mul_le_mul_left (2*k^2) bound
  have a := Nat.mul_le_mul_left (k^2) lower
  have b := Nat.pow_lt_pow_left sz (by decide : 2 ≠ 0)
  have c := Nat.mul_le_mul_left ((8*k)^2) limit
  have d := Nat.mul_lt_mul_of_pos_left b (show 0 < (8*k)^2+1 by omega)
  have g := Nat.mul_le_mul_left ((8*k)^2+1) (hi)
  have j := Nat.mul_le_mul_left ((8*k)^2+1) a
  nlinarith only [c,exc,d,g,j]

/-- The finite bound does not use strong connectivity. -/
theorem bundle_subcubic (A : AutSeq.{0}) (big : Tendsto A.n atTop atTop)
    (cover : ∀ b : ℕ, ∀ᶠ m in atTop, Bundle (A.δ m) b) :
    Tendsto (fun m => (rt (A.δ m) : ℝ)/(A.n m : ℝ)^3) atTop (𝓝 0) := by
  apply rate_of_short A big
  intro k hk
  filter_upwards [big.eventually (eventually_ge_atTop (2*k)),cover (2*k^2*((8*k)^2+1))] with m hn h
  exact bundle_bound hk hn (A.sync m) h
end Cerny.Bridge
