import Degree
import Series

open Polynomial Finset
open scoped BigOperators

namespace GaussianException

theorem quotient_properties (n k a b : ℕ) (hk : k≤n) (ha : 0<a) (hb : 0<b)
    (P : Polynomial ℤ) (hp : gaussian n k=qInteger a*qInteger b*P) :
    P.Monic ∧ P.coeff 0=1 ∧ P.reverse=P ∧
      P.natDegree+(a-1)+(b-1)=k*(n-k) := by
  have hne : P≠0 := by intro h; have h' := gaussian_ne n k hk; apply h'; rw [hp,h,mul_zero]
  have hd : (qInteger a*qInteger b).Monic := (qInteger_monic a ha).mul (qInteger_monic b hb)
  have hm : P.Monic := by
    have h := gaussian_monic n k hk
    rw [hp] at h
    change (qInteger a*qInteger b*P).leadingCoeff=1 at h
    rw [leadingCoeff_mul,hd.leadingCoeff,one_mul] at h
    exact h
  have hc : P.coeff 0=1 := by
    have h := gaussian_constant n k hk
    rw [hp] at h
    simp only [Polynomial.coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton] at h
    simp [qInteger_coeff,ha,hb] at h
    exact h
  have hr : P.reverse=P := by
    have h := congrArg reverse hp
    rw [gaussian_reciprocal n k hk,reverse_mul_of_domain,reverse_mul_of_domain,
      qInteger_reciprocal a ha,qInteger_reciprocal b hb,hp] at h
    exact ((mul_right_inj' (mul_ne_zero (qInteger_ne a ha) (qInteger_ne b hb))).mp h).symm
  have hdeg := congrArg natDegree hp
  rw [gaussian_degree n k hk,natDegree_mul (mul_ne_zero (qInteger_ne a ha) (qInteger_ne b hb)) hne,
    natDegree_mul (qInteger_ne a ha) (qInteger_ne b hb),qInteger_degree a ha,qInteger_degree b hb] at hdeg
  exact ⟨hm,hc,hr,by omega⟩

end GaussianException

namespace GaussianException

open Polynomial Finset

theorem quotient_linear (n k a b : ℕ) (hk : 0<k) (hn : k<n) (ha : 0<a) (hb : 0<b)
    (P : Polynomial ℤ) (hp : gaussian n k=qInteger a*qInteger b*P) :
    P.coeff 1=1-(if 1<a then 1 else 0)-(if 1<b then 1 else 0) := by
  have H := gaussian_linear n k hk hn
  have hzero := (quotient_properties n k a b hn.le ha hb P hp).2.1
  have hmul (p q : Polynomial ℤ) :
      (p*q).coeff 1=p.coeff 0*q.coeff 1+p.coeff 1*q.coeff 0 := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i*q.coeff j)]
    simp [Finset.sum_range_succ]
  rw [hp,hmul,hmul,Polynomial.mul_coeff_zero,hzero] at H
  simp only [qInteger_coeff,ite_eq_left ha,ite_eq_left hb,one_mul,mul_one] at H
  linarith

end GaussianException

namespace GaussianException

open Polynomial Finset

theorem quotient_coeff_formula (n k a b : ℕ) (hk : k≤n) (ha : 0<a) (hb : 0<b)
    (P : Polynomial ℤ) (hp : gaussian n k=qInteger a*qInteger b*P) (t : ℕ) :
    P.coeff t = differences ([1,1]++(List.range k).map (fun j => n-k+j+1))
      (representations ([a,b]++(List.range k).map (fun j => j+1))) t := by
  let W := [a,b]++(List.range k).map (fun j => j+1)
  let O := [1,1]++(List.range k).map (fun j => n-k+j+1)
  have hW : ∀ w∈W, 0<w := by
    intro w hw
    simp [W] at hw
    rcases hw with rfl|rfl|⟨j,_,rfl⟩ <;> omega
  have hpoly : P*(W.map (fun h => (1-X^h : Polynomial ℤ))).prod =
      (O.map (fun h => (1-X^h : Polynomial ℤ))).prod := by
    have h := gaussian_product n k hk
    rw [hp] at h
    simp only [W,O,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,List.map_map,Function.comp_def,mul_one,pow_one]
    have hprod (f : ℕ → Polynomial ℤ) (m : ℕ) : ((List.range m).map f).prod=∏ j ∈ range m, f j := by
      induction m with
      | zero => simp
      | succ m ih => rw [List.range_succ,List.map_append,List.prod_append,ih,Finset.prod_range_succ]; simp
    rw [hprod,hprod]
    change P*((1-X^a)*(1-X^b)*(factorialQ k)) =
      (1-X)*(1-X)*(∏ j ∈ range k, (1-X^(n-k+j+1)))
    rw [← h,← geom_sum_mul_neg X a,← geom_sum_mul_neg X b]
    unfold qInteger
    ring
  have hs := congrArg (fun p : Polynomial ℤ => (p : PS)) hpoly
  simp only [Polynomial.coe_mul] at hs
  have hprod (L : List ℕ) : ((L.map (fun h => (1-X^h : Polynomial ℤ))).prod : PS) =
      (L.map (fun h => 1-(PowerSeries.X:PS)^h)).prod := by
    induction L with
    | nil => simp
    | cons h L ih => simp [ih]
  rw [hprod,hprod] at hs
  have hmul := congrArg (fun p : PS => p*(W.map geom).prod) hs
  rw [mul_assoc,geom_products_inverse W hW,mul_one] at hmul
  rw [count_diff_coeff W O hW,← hmul,Polynomial.coeff_coe]

end GaussianException
