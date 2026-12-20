import Faster.Covering
open Finset
namespace Cerny.Bridge
universe u w
variable {Q : Type u} {α : Type w} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

lemma incompatible {p k i g : ℕ} {A : Finset Q}
    (sy : Synchronizing δ) (hp : 1 ≤ p) (hi : 1 ≤ i) (hn : 2*i ≤ Fintype.card Q)
    (hg : 16*p*i ≤ g)
    (hc : Cover δ p (time (Fintype.card Q) g) (16*p*i))
    (sparse : Sparse δ k i g)
    (hs : 2 ≤ A.card) (hard : Hard δ A (time (Fintype.card Q) i)) : False := by
  set n := Fintype.card Q
  have a : 2*i ≤ 16*p*i := Nat.mul_le_mul_right _ (by omega)
  have room : time n g + time n (2*i) ≤ time n i := by
    have f := time_anti n (show 0 < 2*i by omega) (a.trans hg)
    have r := time_scale n (d:=2) hi (le_of_eq (mul_comm i 2))
    omega
  obtain ⟨v,hv,_,hm⟩ := sparse
  have sm := (Nat.mul_le_mul_right _ hg).trans hm.le
  have bad := cover_count sy rfl hc hv sm room hs hard
  let s := time n (2*i)
  have pos : n ≤ s := time_large (by omega) hn
  have b : n^2 < 2*i*(s+1) := Nat.lt_mul_div_succ _ (by omega)
  have c : n^2 < 4*i*s := by
    have h := Nat.mul_le_mul_left (2*i) (show s+1 ≤ 2*s by omega)
    nlinarith only [b,h]
  change 16*p*i*(2*s) ≤ p*(3*n^2) at bad
  nlinarith only [Nat.mul_lt_mul_of_pos_left c hp,bad,Nat.zero_le (p*n^2)]

/-- A finite uniform estimate, with arbitrary scale schedule g. -/
theorem finite_bound (k p : ℕ) (hk : 1 ≤ k) (hp : 1 ≤ p)
    (g : ℕ → ℕ) (hg : ∀ i ≥ 1, 16*p*i ≤ g i) (g0 : 1 ≤ g 0) :
    ∃ b ≥ 1, ∀ {Q : Type u} {α : Type w} [Fintype Q] [DecidableEq Q]
      (δ : Q → α → Q), StronglyConnected δ → Synchronizing δ → b ≤ Fintype.card Q →
      (∀ i, 8*k ≤ i → i ≤ b → Cover δ p (time (Fintype.card Q) (g i)) (16*p*i)) →
      Short δ k := by
  have gp : ∀ i, 1 ≤ g i := by
    intro i
    rcases Nat.eq_zero_or_pos i with h|h
    · rwa [h]
    exact le_trans (Nat.mul_pos (by omega) h) (hg i h)
  obtain ⟨b,hb,obs⟩ := obstruction.{u,w} (8*k) (by omega) g gp
  refine ⟨2*b,by omega,?_⟩
  intro Q α _ _ δ sc sy hn cov
  apply cheap sy hk (by omega)
  intro A ha
  by_contra! bad
  have size : 2 ≤ A.card := by
    by_contra! h
    have := Nat.mul_le_mul_left (8*k) (show A.card ≤ 1 by omega)
    omega
  obtain ⟨i,lo,up,h⟩ := (obs δ sc (by omega)).resolve_left (by
    intro pos
    obtain ⟨v,hv,hless⟩ := pos A ha
    exact (bad v hv).not_gt hless)
  have hi : 1 ≤ i := by omega
  apply incompatible sy hp hi (by omega) (hg i hi) (cov i lo (by omega)) h size
  intro w hw
  have hwt := hw.trans (time_anti _ (by omega : 0 < 8*k) lo)
  exact le_antisymm (card_img_le _ _) (bad w (by omega))

open Filter
/-- Every fixed loss tolerance admits a quadratic time scale (which
may depend on the tolerance) with p covering images near minimum rank. -/
def Stable (A : AutSeq.{w}) (p : ℕ) :=
  ∀ h : ℕ, 1 ≤ h → ∃ g ≥ h,
    ∀ᶠ m in atTop, Cover (A.δ m) p (time (A.n m) g) h

theorem eventual_bound (A : AutSeq.{w}) (big : Tendsto A.n atTop atTop)
    (p : ℕ) (hp : 1 ≤ p) (stable : Stable A p) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ m in atTop, Short (A.δ m) k := by
  have ex (i : ℕ) : ∃ g ≥ 16*p*max 1 i, ∀ᶠ m in atTop,
      Cover (A.δ m) p (time (A.n m) g) (16*p*max 1 i) :=
    stable _ (Nat.mul_pos (by omega) (by omega))
  choose scale ge cover using ex
  have lower (i) (hi : 1 ≤ i) : 16*p*i ≤ scale i := by
    simpa only [max_eq_right hi] using ge i
  obtain ⟨b,_,f⟩ := finite_bound.{0,w} k p hk hp scale lower (by
    have := ge 0
    simp only [max_eq_left (by decide : 0 ≤ 1),mul_one] at this
    omega)
  have all : ∀ᶠ m in atTop, ∀ i ∈ Icc (8*k) b,
      Cover (A.δ m) p (time (A.n m) (scale i)) (16*p*i) := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have l := (mem_Icc.mp hi).1
    simpa only [max_eq_right (by omega : 1 ≤ i)] using cover i
  filter_upwards [all,big.eventually (eventually_ge_atTop b)] with m h hn
  exact f _ (A.sc m) (A.sync m) hn (fun i l r => h i (mem_Icc.mpr ⟨l,r⟩))

end Cerny.Bridge
