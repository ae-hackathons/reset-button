import Faster.Relative
open Finset
namespace Cerny.Bridge
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

lemma increment {n s m x a b e k g N : ℕ}
    (hn : 0 < n) (hm : m ≤ n) (hs : s ≤ n)
    (hk : n ≤ k*s) (hg : n ≤ g*a)
    (hN : N = 16*k*g) (he : N*e ≤ n) (hd : a ≤ b) (hd' : N*(b-a) ≤ n)
    (h : s*a ≤ s*e + m*(b+e-a) + b*x) : n ≤ 2*k*x := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_sub_cancel_left] at hd'
  rw [show a+z+e-a=z+e by omega] at h
  have c : s*(a+z) ≤ 2*n*(z+e) + (a+z)*x := by
    nlinarith only [h,Nat.mul_le_mul_right e hs,Nat.mul_le_mul_right z hs,
      Nat.mul_le_mul_right (z+e) hm]
  have d : N*s*(a+z) ≤ 4*n*n + N*(a+z)*x := by
    nlinarith only [Nat.mul_le_mul_left N c, Nat.mul_le_mul_left n hd',Nat.mul_le_mul_left n he]
  by_contra! bad
  rw [hN] at d
  have h1 := Nat.mul_le_mul_right (g*(a+z)) hk
  have h2 := Nat.mul_le_mul_right (g*(a+z)) bad.le
  have h3 := Nat.mul_le_mul_left n (hg.trans (Nat.mul_le_mul_left g (Nat.le_add_right a z)))
  nlinarith only [d,h1,h2,h3,Nat.mul_pos hn hn]

theorem grow {R S : Finset Q} {l B e V U n k g N : ℕ}
    (hn : n = Fintype.card Q) (hnp : 0 < n)
    (hR : R.Nonempty) (hs : S ⊆ R)
    (ret : Returns δ R l B e) (hard : Hard δ S V)
    (hk : n ≤ k*S.card) (hg : n ≤ g*M δ R U)
    (hN : N = 16*k*g) (hNp : 1 ≤ N)
    (he : N*e ≤ n) (hV : U+B*N ≤ V) :
    n ≤ 2*k*(W δ R S V \ W δ R S l).card := by
  have hm : R.card ≤ n := hn.symm ▸ card_le_univ R
  have mono (i) := M_mono (δ:=δ) R
    (show U+B*i ≤ U+B*(i+1) by rw [Nat.mul_add]; omega)
  obtain ⟨i,hi,drop⟩ := exists_small_drop (fun j => n - M δ R (U+B*j))
    (fun i => Nat.sub_le_sub_left (mono i) n) N n hNp (by omega)
  have ht : U+B*i+B ≤ V := by
    rw [show U+B*i+B = U+B*(i+1) by ring]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left B hi) _).trans hV
  have h := count hR ret hs hard ht
  rw [show U+B*i+B = U+B*(i+1) by ring] at h
  have cap := (M_le (δ:=δ) R (U+B*(i+1))).trans hm
  have inc := mono i
  have eq : n-M δ R (U+B*i) - (n-M δ R (U+B*(i+1))) =
      M δ R (U+B*(i+1)) - M δ R (U+B*i) := by omega
  rw [eq] at drop
  exact increment hnp hm ((card_le_card hs).trans hm) hk
    (hg.trans (Nat.mul_le_mul_left _ (M_mono R (Nat.le_add_right _ _)))) hN he inc drop h

def time (n a : ℕ) := n^2 / a

lemma time_anti {a b : ℕ} (n : ℕ) (ha : 0 < a) (h : a ≤ b) :
    time n b ≤ time n a := Nat.div_le_div_left h ha

lemma time_scale (n : ℕ) {a b d : ℕ} (ha : 0 < a) (h : a*d ≤ b) :
    time n b * d ≤ time n a := by
  apply (Nat.le_div_iff_mul_le ha).mpr
  rw [mul_assoc,mul_comm d]
  exact (Nat.mul_le_mul_left _ h).trans (Nat.div_mul_le_self _ _)

lemma time_large {n a : ℕ} (ha : 0 < a) (hn : a ≤ n) : n ≤ time n a := by
  apply (Nat.le_div_iff_mul_le ha).mpr
  rw [sq]
  exact Nat.mul_le_mul_left _ hn

lemma room {n j a N : ℕ} (hj : 0 < j) (hN : 1 ≤ N) (ha : (2*j)*N ≤ a) :
    time n (2*j) + (3*time n (4*a))*N ≤ time n j := by
  have hp : 0 < a := by nlinarith
  have l := time_scale n (d:=4) hp (le_of_eq (mul_comm a 4))
  have m := time_scale n (d:=N) (by omega : 0 < 2*j) ha
  have r := time_scale n (d:=2) hj (le_of_eq (mul_comm j 2))
  have w := Nat.mul_le_mul_right N (show 3*time n (4*a) ≤ time n a by omega)
  omega

end Cerny.Bridge
