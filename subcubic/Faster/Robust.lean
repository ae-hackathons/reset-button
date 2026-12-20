import Faster.Game
open Finset Filter Topology
namespace Cerny.Bridge
open scoped Classical
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

lemma rich {d i k T : ℕ} (_hk : 1 ≤ k) (hi : 1 ≤ i) (sy : Synchronizing δ)
    (count : Fintype.card Q < k*(ranks δ T).card)
    (dp : 1 ≤ d) (few : (gates δ d).card ≤ 16*i)
    (cap : T ≤ Fintype.card Q^2) (w : List α) (l : w.length + d ≤ T) :
    ∃ e ∈ gates δ d, Fintype.card Q < 16*i*k*(support δ T d e w).card := by
  have lb := (card_le_card (covered sy dp cap w l)).trans card_biUnion_le
  by_contra! small
  have ub : ∑ e ∈ gates δ d, 16*i*k*(support δ T d e w).card ≤
      ∑ _ ∈ gates δ d, Fintype.card Q := sum_le_sum small
  rw [← mul_sum,sum_const,smul_eq_mul] at ub
  have a := Nat.mul_le_mul_left (16*i*k) lb
  have b := Nat.mul_le_mul_right (Fintype.card Q) few
  have c := Nat.mul_lt_mul_of_pos_left count (show 0 < 16*i by omega)
  nlinarith only [a,b,c,ub]

/-- There is one pair, fixed before any perturbation. An adversary
can insert a short arbitrary word and still leave linearly many ranks
able to reach that same pair at their first possible merger. -/
def Lock (δ : Q → α → Q) (k i h : ℕ) :=
  let n := Fintype.card Q
  let s := time n (2*i)
  let L := time n (64*i^2)
  let T := time n (2*k)
  ∃ v : List α, v.length ≤ time n h ∧ h * (spectrum δ (img δ univ v) s).card < s ∧
    ∃ d ∈ Icc (s/2+1) s, d ∉ spectrum δ (img δ univ v) s ∧
      (gates δ d).card ≤ 16*i ∧ ∃ e ∈ gates δ d, ∃ p : List α, p.length ≤ s ∧
        ∀ u : List α, u.length ≤ L →
          n < 16*i*k*(support δ T d e (p++u++v)).card

theorem lock_of_escape {k i h : ℕ} (hk : 1 ≤ k) (hi : 8*k ≤ i) (hh : 64*i^2 ≤ h)
    (nb : 2*i ≤ Fintype.card Q) (sy : Synchronizing δ) (bad : ¬ Short δ k)
    (esc : Escape δ (8*k) i h) : Lock δ k i h := by
  set n := Fintype.card Q
  let s := time n (2*i)
  let L := time n (64*i^2)
  let T := time n (2*k)
  have ip : 1 ≤ i := by omega
  have ip2 : 1 ≤ i^2 := by exact Nat.pow_pos (by omega : 0 < i)
  obtain ⟨v,hv,esc'⟩ := esc
  have sp : h*(spectrum δ (img δ univ v) s).card < s := by
    simpa [s,n] using (esc' [] (Nat.zero_le _)).1
  have low := Nat.mul_le_mul_right (spectrum δ (img δ univ v) s).card
    (show 4 ≤ h by omega)
  obtain ⟨d,hd,few⟩ := narrow_gap (i:=i) rfl ip (s:=s) rfl nb δ _
    (low.trans sp.le)
  obtain ⟨mem,no⟩ := mem_sdiff.mp hd
  obtain ⟨dl,du⟩ := mem_Icc.mp mem
  have cap : T ≤ n^2 := Nat.div_le_self _ _
  have room : L*(32*i) ≤ s :=
    time_scale n (by omega : 0 < 2*i) (by ring_nf; exact le_rfl : 2*i*(32*i) ≤ 64*i^2)
  have cost : (gates δ d).card*(2*L) ≤ s := by
    have w := Nat.mul_le_mul_right (2*L) few
    nlinarith only [w,room]
  have twice : s*2 ≤ T :=
    time_scale n (by omega : 0 < 2*k) (by omega : 2*k*2 ≤ 2*i)
  let P (e : Q × Q) (w : List α) := n < 16*i*k*(support δ T d e w).card
  have mono : ∀ e u z, P e (u++z) → P e u :=
    fun e u z g => lt_of_lt_of_le g (Nat.mul_le_mul_left _
      (card_le_card (support_anti T d e u z)))
  have alive : ∀ w : List α, w.length ≤ (gates δ d).card*(2*L) → ∃ e ∈ gates δ d, P e w := by
    intro w hw
    exact rich hk ip sy (many_ranks hk sy bad) (by omega) few cap w (by change w.length + d ≤ T;omega)
  obtain ⟨e,he,p,hp,all⟩ := persistent _ _ P mono alive
  refine ⟨v,hv,sp,d,mem,no,few,e,he,p,hp.trans cost,?_⟩
  intro u hu
  change u.length ≤ L at hu
  have vl : v.length ≤ L := hv.trans (time_anti n (by omega) hh)
  rw [List.append_assoc]
  exact all (u++v) (by rw [List.length_append];omega)

theorem global_lock (fail : ¬ Universal) :
    ∃ (A : AutSeq.{0}) (k i : ℕ), Tendsto A.n atTop atTop ∧ 1 ≤ k ∧ 8*k ≤ i ∧
      (∀ m, ¬ Short (A.δ m) k) ∧
      ∀ h : ℕ, 64*i^2 ≤ h → ∃ᶠ m in atTop, Lock (A.δ m) k i h := by
  obtain ⟨A,k,i,big,hk,hi,slow,esc⟩ := global_escape fail
  refine ⟨A,k,i,big,hk,hi,slow,?_⟩
  intro h hh
  have ip2 : 1 ≤ i^2 := by exact Nat.pow_pos (by omega : 0 < i)
  apply ((esc h (by omega)).and_eventually (big.eventually (eventually_ge_atTop (2*i)))).mono
  exact fun m g => lock_of_escape hk hi hh g.2 (A.sync m) (slow m) g.1
end Cerny.Bridge
