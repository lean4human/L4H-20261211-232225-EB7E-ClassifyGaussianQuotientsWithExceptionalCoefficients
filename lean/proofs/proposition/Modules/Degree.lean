import Cyclotomic
import Mathlib.Algebra.Polynomial.Reverse

open Polynomial Finset
open scoped BigOperators

namespace GaussianException

theorem factor_degree (n : ℕ) (hn : 0<n) :
    (1-X^n : Polynomial ℤ).natDegree=n := by
  rw [natDegree_sub_eq_right_of_natDegree_lt]
  · simp
  · simp [hn]

theorem factor_leading (n : ℕ) (hn : 0<n) :
    (1-X^n : Polynomial ℤ).leadingCoeff = -1 := by
  rw [leadingCoeff_sub_of_degree_lt']
  · simp
  · simp [hn]

theorem factorial_degree (n : ℕ) : (factorialQ n).natDegree=n*(n+1)/2 := by
  induction n with
  | zero => simp [factorialQ]
  | succ n ih =>
    rw [factorialQ_succ,natDegree_mul (factorialQ_ne _) (by
      intro h
      have hh := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
      simp at hh), ih,factor_degree _ (by omega)]
    have h : (n+1)*(n+1+1)=n*(n+1)+2*(n+1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by decide : 0<2)]

theorem gaussian_degree (n k : ℕ) (hk : k≤n) : (gaussian n k).natDegree=k*(n-k) := by
  have hh := congrArg Polynomial.natDegree (gaussian_factorial n k hk)
  rw [natDegree_mul (mul_ne_zero (gaussian_ne _ _ hk) (factorialQ_ne _)) (factorialQ_ne _),
    natDegree_mul (gaussian_ne _ _ hk) (factorialQ_ne _),factorial_degree,factorial_degree,factorial_degree] at hh
  have h : n = k+(n-k) := by omega
  have he : n*(n+1) = k*(k+1)+(n-k)*(n-k+1)+2*(k*(n-k)) := by
    calc
      n*(n+1) = (k+(n-k))*(k+(n-k)+1) := by conv_lhs => rw [h]
      _ = _ := by ring
  have even_mul_succ (m : ℕ) : m*(m+1)%2=0 := by
    rw [Nat.mul_mod]
    have hm := Nat.mod_lt m (by decide : 0<2)
    have hh : (m+1)%2 = (m%2+1)%2 := by omega
    rw [hh]
    interval_cases (m%2) <;> decide
  have h1 := even_mul_succ k
  have h2 := even_mul_succ (n-k)
  have h3 := even_mul_succ n
  omega

end GaussianException

namespace GaussianException

open Polynomial Finset
open scoped BigOperators

theorem qInteger_coeff (n t : ℕ) : (qInteger n).coeff t = if t<n then 1 else 0 := by
  classical
  rw [qInteger,Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_X_pow,Finset.mem_range]

theorem qInteger_degree (n : ℕ) (hn : 0<n) : (qInteger n).natDegree=n-1 := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro t ht
    rw [qInteger_coeff,ite_eq_right]
    omega
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [qInteger_coeff,ite_eq_left (by omega)]
    norm_num

theorem qInteger_monic (n : ℕ) (hn : 0<n) : (qInteger n).Monic := by
  unfold Monic leadingCoeff
  rw [qInteger_degree n hn,qInteger_coeff,ite_eq_left (by omega)]

theorem qInteger_reciprocal (n : ℕ) (hn : 0<n) : (qInteger n).reverse=qInteger n := by
  ext t
  rw [coeff_reverse, qInteger_degree n hn,qInteger_coeff,qInteger_coeff]
  by_cases ht : t≤n-1
  · rw [revAt_le ht]
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
  · change (if (if t≤n-1 then n-1-t else t)<n then 1 else 0) = _
    rw [ite_eq_right ht]

end GaussianException

namespace GaussianException

open Polynomial Finset

theorem factor_reciprocal (n : ℕ) (hn : 0<n) :
    (1-X^n : Polynomial ℤ).reverse = -(1-X^n) := by
  ext t
  rw [coeff_reverse,factor_degree n hn,coeff_neg]
  simp only [coeff_sub,coeff_one,coeff_X_pow]
  by_cases ht : t≤n
  · rw [revAt_le ht]
    by_cases h0 : t=0 <;> by_cases h1 : t=n <;>
      simp [h0,h1,hn.ne',Ne.symm hn.ne',show n-t=0 ↔ t=n by omega,show n-t=n ↔ t=0 by omega]
  · change ((if (if t≤n then n-t else t)=0 then 1 else 0) -
      (if (if t≤n then n-t else t)=n then 1 else 0) : ℤ) = _
    simp [ht,show t≠0 by omega,show t≠n by omega]

theorem factorial_reciprocal (n : ℕ) :
    (factorialQ n).reverse=(-1 : Polynomial ℤ)^n*factorialQ n := by
  induction n with
  | zero =>
    simp only [factorialQ,range_zero,prod_empty,pow_zero,mul_one]
    ext t
    rw [coeff_reverse,natDegree_one]
    by_cases ht : t=0
    · subst t; rfl
    · have hh : ¬t≤0 := by omega
      change (1 : Polynomial ℤ).coeff (if t≤0 then 0-t else t) = _
      rw [ite_eq_right hh]
  | succ n ih =>
    rw [factorialQ_succ,reverse_mul_of_domain, ih,factor_reciprocal _ (by omega),pow_succ]
    ring

set_option maxHeartbeats 1000000 in
theorem gaussian_reciprocal (n k : ℕ) (hk : k≤n) :
    (gaussian n k).reverse=gaussian n k := by
  have H := congrArg Polynomial.reverse (gaussian_factorial n k hk)
  simp only [reverse_mul_of_domain,factorial_reciprocal] at H
  have he : (-1 : Polynomial ℤ)^k * (-1 : Polynomial ℤ)^(n-k) = (-1 : Polynomial ℤ)^n := by
    rw [← pow_add,Nat.add_sub_of_le hk]
  have hh : (gaussian n k).reverse * (factorialQ k*factorialQ (n-k)) * (-1 : Polynomial ℤ)^n =
      gaussian n k * (factorialQ k*factorialQ (n-k)) * (-1 : Polynomial ℤ)^n := by
    calc
      _ = (gaussian n k).reverse * ((-1 : Polynomial ℤ)^k * factorialQ k) * ((-1 : Polynomial ℤ)^(n-k)*factorialQ (n-k)) := by rw [← he]; ring
      _ = (-1 : Polynomial ℤ)^n*factorialQ n := H
      _ = _ := by rw [← gaussian_factorial n k hk]; ring
  exact (mul_left_inj' (mul_ne_zero (factorialQ_ne _) (factorialQ_ne _))).mp
    ((mul_left_inj' (pow_ne_zero _ (by norm_num))).mp hh)

end GaussianException

namespace GaussianException

open Polynomial Finset

theorem gaussian_constant (n k : ℕ) (hk : k≤n) : (gaussian n k).coeff 0=1 := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by omega
    subst k
    simp [gaussian_zero]
  | succ n ih =>
    rcases k with _|k
    · simp [gaussian_zero]
    by_cases he : k=n
    · subst k
      simp [gaussian_diagonal]
    · have hn : k<n := by omega
      rw [gaussian_pascal n k hn.le,coeff_add,coeff_mul,ih (k+1) (by omega)]
      simp [coeff_X_pow,show 0≠n-k by omega]

theorem gaussian_monic (n k : ℕ) (hk : k≤n) : (gaussian n k).Monic := by
  change (gaussian n k).leadingCoeff=1
  rw [← coeff_zero_reverse,gaussian_reciprocal n k hk,gaussian_constant n k hk]

theorem gaussian_linear (n k : ℕ) (hk : 0<k) (hn : k<n) :
    (gaussian n k).coeff 1=1 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hj : j<n := by omega
    rw [gaussian_pascal n j hj.le,coeff_add]
    by_cases h : j+1=n
    · rw [h,gaussian_diagonal]
      have hm : n-j=1 := by omega
      rw [hm,pow_one]
      simp [gaussian_constant n j hj.le,Polynomial.coeff_one]
    · have hlt : j+1<n := by omega
      rw [ih (j+1) (by omega) hlt,coeff_mul]
      conv_rhs => rw [← add_zero (1 : ℤ)]
      congr 1
      apply Finset.sum_eq_zero
      intro x hx
      have hh := Finset.mem_antidiagonal.mp hx
      rw [coeff_X_pow,ite_eq_right,zero_mul]
      omega

end GaussianException
