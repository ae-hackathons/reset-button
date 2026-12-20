import Faster.Outer
open Filter Topology Finset
namespace Cerny.Faster

def Window (k p : ℕ) := (k=4050 ∧ p=900) ∨ (k=4985 ∧ p=5) ∨ (k=2498 ∧ p=2492)

def Edge (c : ℝ) := c ≤ 1/10000000000 ∨
  (1/2-1/10000000000 ≤ c ∧ c ≤ 1/2+1/10000000000)

lemma window_floor {c s : ℝ} {k p : ℕ} (hw : Window k p) (hc : Edge c) (hc0 : 0 ≤ c)
    (hl : k ≤ 10000*s) (hu : 10000*s ≤ (k:ℝ)+1) :
    (p:ℝ)/10000 + 1/2000 ≤ gc c s := by
  unfold gc
  rcases hc with h|⟨h,h'⟩
  · have hs : 10000*s ≤ 4986 := by
      rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at hu <;> linarith
    rw [ite_eq_left (by linarith)]
    have hm := mul_le_mul_of_nonneg_left
      (show max (2*s-c) 0 ≤ 1 from max_le (by linarith) (by norm_num)) hc0
    rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at hu ⊢ <;> linarith
  · rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at hl hu ⊢
    · rw [ite_eq_right (by linarith)]; nlinarith
    · rw [ite_eq_right (by linarith)]; nlinarith
    · rw [ite_eq_left (by linarith),max_eq_right (by linarith)]; linarith

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}
set_option maxHeartbeats 1200000 in
theorem save [Nonempty Q] (hsync : Synchronizing δ) {a n k p : ℕ} (hn : n = Fintype.card Q)
    (hnn : 100000 ≤ n) (ha : 1000*a ≤ 501*n)
    {c ε : ℝ} (hc : Edge c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (he : 0 < ε) (heu : ε ≤ 1/10)
    (hw : Window k p) (fast : Fast δ k p)
    (st : ∀ r : ℕ, a ≤ r → r + 2 ≤ n → ε*n ≤ ((n-r : ℕ):ℝ) →
      ((lam δ (r+1)-lam δ r : ℕ):ℝ) ≤ (gc c (((n-r : ℕ):ℝ)/n) + ε)*(n:ℝ)^2) :
    (lam δ (n-1):ℝ) + (n:ℝ)^3/40000000 ≤ (lam δ a:ℝ) +
     (n:ℝ)^3 * (∫ x in (0:ℝ)..(((n-a : ℕ):ℝ)/n), gc c x) +
     ε*(n:ℝ)^3 + (ε*n+1)*(n:ℝ)^2/2 := by
  have nk : 2498 ≤ k ∧ k ≤ 4985 := by unfold Window at hw; omega
  have kr := Nat.mul_le_mul_right n nk.1
  have ks := Nat.mul_le_mul_right n nk.2
  let T := Ico (n-(k*n+n)/10000+1) (n-k*n/10000)
  have sub : T ⊆ Ico a (n-1) := by
    intro r hr
    obtain ⟨l,u⟩ := mem_Ico.mp hr
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have ct : n ≤ 20000*T.card := by unfold T;rw [Nat.card_Ico];omega
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have pos (r : ℕ) (hr : r ∈ T) :
      k*n ≤ 10000*(n-r) ∧ 10000*(n-r) ≤ k*n+n := by
    obtain ⟨l,u⟩ := mem_Ico.mp hr
    constructor <;> omega
  let pen := fun r => if r ∈ T then (n:ℝ)^2/2000 else 0
  have z (r) : 0 ≤ pen r := by unfold pen;split <;> positivity
  have pen0 : ∀ r, ((Fintype.card Q - r : ℕ) : ℝ) < ε * Fintype.card Q → pen r = 0 := by
    rw [← hn]
    intro r hr
    apply ite_eq_right
    intro h
    have h1 : 2498*(n:ℝ) ≤ 10000*((n-r:ℕ):ℝ) := by exact_mod_cast kr.trans (pos r h).1
    linarith [mul_le_mul_of_nonneg_right heu np.le]
  have hstep : ∀ r : ℕ, a ≤ r → r + 2 ≤ Fintype.card Q →
      ε * Fintype.card Q ≤ ((Fintype.card Q - r : ℕ) : ℝ) →
      ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) + pen r ≤
        (gc c (((Fintype.card Q - r : ℕ) : ℝ) / Fintype.card Q) + ε) *
          (Fintype.card Q : ℝ) ^ 2 := by
    rw [← hn]
    intro r l u g
    unfold pen
    split
    next hr =>
      obtain ⟨ls,us⟩ := pos r hr
      have cost := fast.step hsync (r := r) (by omega) (by rwa [← hn])
      rw [← hn] at cost
      have cr : 10000*((lam δ (r+1)-lam δ r:ℕ):ℝ) ≤ p*(n:ℝ)^2 := by exact_mod_cast cost
      have low : (k:ℝ) * n ≤ 10000*((n-r:ℕ):ℝ) := by exact_mod_cast ls
      have high : 10000*((n-r:ℕ):ℝ) ≤ (k:ℝ)*n+n := by exact_mod_cast us
      have f := window_floor (s := ((n-r:ℕ):ℝ)/n) hw hc hc0
        (by rw [← mul_div_assoc,le_div_iff₀ np];exact low)
        (by rw [← mul_div_assoc,div_le_iff₀ np];linarith)
      nlinarith only [cr,mul_le_mul_of_nonneg_right f (sq_nonneg (n:ℝ)),
        mul_nonneg he.le (sq_nonneg (n:ℝ))]
    next => simpa using st r l u g
  have sm := sum_steps_pen hsync hc0 hc1 he.le he.le (a := a) (by omega) (by omega) pen z pen0 hstep
  rw [← hn] at sm
  have sav : (n:ℝ)^3/40000000 ≤ ∑ r ∈ Ico a (n-1), pen r := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ => z r))
    have eq : ∑ r ∈ T, pen r = ∑ _r ∈ T, (n:ℝ)^2/2000 :=
      sum_congr rfl (fun r hr => ite_eq_left hr)
    rw [eq,sum_const,nsmul_eq_mul]
    have ct' : (n:ℝ) ≤ 20000*T.card := by exact_mod_cast ct
    nlinarith only [mul_le_mul_of_nonneg_right ct' (sq_nonneg (n:ℝ))]
  have tel := lam_telescope hsync (a:=a) (b:=n-1) (by omega) (by omega)
  rw [tel,Nat.cast_add,Nat.cast_sum]
  linarith only [sm,sav]

end Cerny.Faster
