import Faster.HalfCut
open Finset
namespace Cerny.Faster
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}
open scoped Classical

/-- In the wider regime the ordinary crossing term suffices. -/
lemma wide_arith {n m d t : ℕ}
    (hn : 0 < n) (hlo : 515*n ≤ 1000*m) (hhi : 1000*m ≤ 994*n)
    (hd : 4994*n ≤ 10000*d) (ht : 498*n^2 ≤ 2000*t)
    (h : 2*t + (n*d + (n-m)*(d+1-(n-m))) ≤ n*(n-1)) : False := by
  let x := n-m
  have l : 6*n ≤ 1000*x := by unfold x; omega
  have u : 1000*x ≤ 485*n := by unfold x; omega
  have hu : x ≤ d+1 := by omega
  have aux := Nat.mul_le_mul_left x (show 4994*n ≤ 10000*(d+1-x+x) by omega)
  have par := Nat.mul_le_mul_left n hd
  have sq := Nat.mul_le_mul_left n (show n-1 ≤ n by omega)
  change 2*t + (n*d + x*(d+1-x)) ≤ _ at h
  have v := Nat.mul_le_mul_left n l
  have p := Nat.mul_le_mul_left (1000*x - 6*n) u
  have pp : 1000*x - 6*n + 6*n = 1000*x := by omega
  have q := congrArg (fun z => z * (1000*x)) pp
  have r := congrArg (fun z => z * (485*n)) pp
  nlinarith only [sq,aux,par,h,ht,q,r,p,v,Nat.mul_pos hn hn]

lemma middle_arith {n m d t : ℕ}
    (hn : 0 < n) (hlo : 515*n ≤ 1000*m) (hhi : 1000*m ≤ 800*n)
    (hd : 4970*n ≤ 10000*d) (ht : 498*n^2 ≤ 2000*t)
    (h : 2*t + (n*d + (n-m)*(d+1-(n-m))) ≤ n*(n-1)) : False := by
  let x := n-m
  have l : 200*n ≤ 1000*x := by unfold x; omega
  have u : 1000*x ≤ 485*n := by unfold x; omega
  have hu : x ≤ d+1 := by omega
  have aux := Nat.mul_le_mul_left x (show 4970*n ≤ 10000*(d+1-x+x) by omega)
  have par := Nat.mul_le_mul_left n hd
  have sq := Nat.mul_le_mul_left n (show n-1 ≤ n by omega)
  change 2*t + (n*d + x*(d+1-x)) ≤ _ at h
  have v := Nat.mul_le_mul_left n l
  have p := Nat.mul_le_mul_left (1000*x - 200*n) u
  have pp : 1000*x - 200*n + 200*n = 1000*x := by omega
  have q := congrArg (fun z => z * (1000*x)) pp
  have r := congrArg (fun z => z * (485*n)) pp
  nlinarith only [sq,aux,par,h,ht,q,r,p,v,Nat.mul_pos hn hn]

/-- Quantitative input to Gu's clique lemma. -/
lemma degree_numbers {n e m D k J I : ℕ}
    (hn : 1000000 ≤ n) (he : 160000*e ≤ n)
    (hk : 2498*n ≤ 10000*k) (hm : m ≤ n)
    (hu : 100000*(m+e-D) ≤ 49942*n)
    (hgap : 1000*(m+e-D)+n ≤ 1000*m)
    (ranges : (100000*(m+e-D) ≤ 49302*n ∧ 4985*n ≤ 10000*m ∧ 1000*m ≤ 515*n) ∨
      (100000*(m+e-D) ≤ 49702*n ∧ 515*n ≤ 1000*m ∧ 1000*m ≤ 800*n) ∨
      800*n ≤ 1000*m)
    (hj : 85000 ≤ J)
    (hi : 1000000000 * 2^J ≤ I) :
    8 * (e : ℝ) + 2 * (n : ℝ) / ((J : ℝ) - 1) <
      2 * (k : ℝ) - ((m+e-D : ℕ) : ℝ) - 2 ^ J * (n : ℝ) / I ∧
    4 * (e : ℝ) * m + 2 * (n : ℝ) / ((J : ℝ) - 1) *
        ((m+e-D : ℕ) : ℝ) <
      (2 * (k : ℝ) - ((m+e-D : ℕ) : ℝ) -
        2 ^ J * (n : ℝ) / I) * ((m : ℝ) - ((m+e-D : ℕ) : ℝ)) := by
  set M := m+e-D
  have nn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : 160000*(e : ℝ) ≤ n := by exact_mod_cast he
  have h2 : 2498*(n : ℝ) ≤ 10000*k := by exact_mod_cast hk
  have h3 : 100000*(M : ℝ) ≤ 49942*n := by exact_mod_cast hu
  have h4 : 1000*(M : ℝ)+n ≤ 1000*m := by exact_mod_cast hgap
  have hh : (m : ℝ) ≤ n := by exact_mod_cast hm
  have h5 : (85000 : ℝ) ≤ J := by exact_mod_cast hj
  have h6 : (1000000000 : ℝ)*2^J ≤ I := by exact_mod_cast hi
  have hh1 : 2*(n : ℝ)/(J-1 : ℝ) ≤ n/42000 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hh2 : 2^J*(n : ℝ)/I ≤ n/1000000000 := by
    have hI : (0 : ℝ) < I := lt_of_lt_of_le (by positivity) h6
    rw [div_le_iff₀ hI]
    nlinarith
  constructor
  · linarith
  · have he' := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (m : ℝ))
    have hmp := mul_le_mul_of_nonneg_right hh1 (by positivity : 0 ≤ (M : ℝ))
    have bound := mul_le_mul_of_nonneg_left h3 nn.le
    have product (u v : ℝ) (hu' : 0 ≤ u) (hv' : 0 ≤ v)
        (l : u*n ≤ 2 * (k : ℝ) - M - 2 ^ J * n / I) (r : v*n ≤ (m:ℝ) - M) :=
      mul_le_mul l r (by positivity) (by exact (show 0 ≤ u*n by positivity).trans l)
    rcases ranges with ⟨l,r,s⟩ | ⟨l,r,s⟩ | r
    · have l' : 100000*(M : ℝ) ≤ 49302*(n:ℝ) := by exact_mod_cast l
      have r' : 4985*(n:ℝ) ≤ 10000*(m:ℝ) := by exact_mod_cast (show 4985*n ≤ 10000*m by omega)
      have s' : 1000*(m:ℝ) ≤ 515*(n:ℝ) := by exact_mod_cast (show 1000*m ≤ 515*n by omega)
      have g := product (657/100000) (548/100000) (by norm_num) (by norm_num)
        (by linarith) (by linarith)
      nlinarith only [g,he',hmp,bound,mul_le_mul_of_nonneg_left s' nn.le,sq_pos_of_pos nn]
    · have l' : 100000*(M : ℝ) ≤ 49702*(n:ℝ) := by exact_mod_cast l
      have r' : 5150*(n:ℝ) ≤ 10000*(m:ℝ) := by exact_mod_cast (show 5150*n ≤ 10000*m by omega)
      have s' : 1000*(m:ℝ) ≤ 800*(n:ℝ) := by exact_mod_cast (show 1000*m ≤ 800*n by omega)
      have g := product (257/100000) (1798/100000) (by norm_num) (by norm_num)
        (by linarith) (by linarith)
      nlinarith only [g,he',hmp,bound,mul_le_mul_of_nonneg_left s' nn.le,sq_pos_of_pos nn]
    · have l' : 100000*(M : ℝ) ≤ 49942*(n:ℝ) := h3
      have r' : 8000*(n:ℝ) ≤ 10000*(m:ℝ) := by exact_mod_cast (show 8000*n ≤ 10000*m by omega)
      have s' : 1000*(m:ℝ) ≤ 1000*(n:ℝ) := by exact_mod_cast (show 1000*m ≤ 1000*n by omega)
      have g := product (17/100000) (30058/100000) (by norm_num) (by norm_num)
        (by linarith) (by linarith)
      nlinarith only [g,he',hmp,bound,mul_le_mul_of_nonneg_left s' nn.le,sq_pos_of_pos nn]

end Cerny.Faster
