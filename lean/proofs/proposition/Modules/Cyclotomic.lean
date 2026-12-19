import Gaussian
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.Nat.Factorization.Basic

open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators

namespace GaussianException

theorem cyclotomic_factors (n : ℕ) (hn : 0<n) :
    normalizedFactors (cyclotomic n ℤ) = {cyclotomic n ℤ} := by
  rw [normalizedFactors_irreducible (cyclotomic.irreducible hn), (cyclotomic.monic n ℤ).normalize_eq_self]

theorem factors_prod_count {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → Polynomial ℤ) (hn : ∀ x∈S, f x≠0) (p : Polynomial ℤ) :
    (normalizedFactors (∏ i ∈ S, f i)).count p = ∑ i ∈ S, (normalizedFactors (f i)).count p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha, normalizedFactors_mul (hn a (mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr (fun i hi => hn i (mem_insert_of_mem hi))),Multiset.count_add]
    rw [ih (fun i hi => hn i (mem_insert_of_mem hi))]

end GaussianException

namespace GaussianException

theorem qInteger_factor_count (n d : ℕ) (hn : 0<n) :
    (normalizedFactors (qInteger n)).count (cyclotomic d ℤ) =
      if d∈n.divisors.erase 1 then 1 else 0 := by
  rw [qInteger,← prod_cyclotomic_eq_geom_sum hn ℤ,factors_prod_count _ _ (fun i _ => cyclotomic_ne_zero i ℤ)]
  have h (i : ℕ) (hi : i∈n.divisors.erase 1) :
      (normalizedFactors (cyclotomic i ℤ)).count (cyclotomic d ℤ) = if i=d then 1 else 0 := by
    have hp : 0 < i := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hi)).1 hn
    rw [cyclotomic_factors i hp]
    by_cases he : i=d
    · subst d; simp
    · have hne : cyclotomic d ℤ ≠ cyclotomic i ℤ := fun h => he (cyclotomic_injective h).symm
      simp [he,hne]
  rw [Finset.sum_congr rfl h]
  simp

end GaussianException

namespace GaussianException

theorem factor_X_count (n d : ℕ) (hn : 0<n) :
    (normalizedFactors (1-X^n : Polynomial ℤ)).count (cyclotomic d ℤ) =
      if d∣n then 1 else 0 := by
  have he : (1-X^n : Polynomial ℤ) = -(∏ i ∈ n.divisors, cyclotomic i ℤ) := by
    rw [prod_cyclotomic_eq_X_pow_sub_one hn ℤ]
    ring
  have hnneg : normalizedFactors (-(∏ i ∈ n.divisors, cyclotomic i ℤ)) = normalizedFactors (∏ i ∈ n.divisors, cyclotomic i ℤ) := by
    apply Associated.normalizedFactors_eq
    exact ⟨-1, by simp⟩
  rw [he,hnneg,factors_prod_count _ _ (fun i _ => cyclotomic_ne_zero i ℤ)]
  have h (i : ℕ) (hi : i∈n.divisors) :
      (normalizedFactors (cyclotomic i ℤ)).count (cyclotomic d ℤ) = if i=d then 1 else 0 := by
    have hp : 0 < i := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hi).1 hn
    rw [cyclotomic_factors i hp]
    by_cases he : i=d
    · subst d; simp
    · have hne : cyclotomic d ℤ ≠ cyclotomic i ℤ := fun h => he (cyclotomic_injective h).symm
      simp [he,hne]
  rw [Finset.sum_congr rfl h]
  simp [Nat.mem_divisors,hn.ne']

end GaussianException

namespace GaussianException

theorem factorial_factor_count (n d : ℕ) :
    (normalizedFactors (factorialQ n)).count (cyclotomic d ℤ) = n/d := by
  unfold factorialQ
  rw [factors_prod_count]
  · have h (i : ℕ) (_ : i∈range n) :
        (normalizedFactors (1-X^(i+1) : Polynomial ℤ)).count (cyclotomic d ℤ) =
          if d∣i+1 then 1 else 0 := factor_X_count _ _ (by omega)
    rw [Finset.sum_congr rfl h, ← Finset.sum_filter]
    simp only [Finset.sum_const,smul_eq_mul,mul_one]
    rw [← Nat.Ioc_filter_dvd_card_eq_div n d]
    apply Finset.card_bij (fun i _ => i+1)
    · intro i hi
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ioc] at hi ⊢
      exact ⟨⟨by omega,by omega⟩,hi.2⟩
    · intro a _ b _ h
      omega
    · intro x hx
      simp only [Finset.mem_filter,Finset.mem_Ioc] at hx
      refine ⟨x-1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,by omega⟩
      simpa [Nat.sub_add_cancel hx.1.1] using hx.2
  · intro j _ h
    have h' := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
    simp at h'

end GaussianException

namespace GaussianException

theorem gaussian_ne (n k : ℕ) (hk : k≤n) : gaussian n k≠0 := by
  intro h
  have he := gaussian_factorial n k hk
  rw [h,zero_mul,zero_mul] at he
  exact factorialQ_ne n he.symm

theorem gaussian_factor_count (n k d : ℕ) (hk : k≤n) :
    (normalizedFactors (gaussian n k)).count (cyclotomic d ℤ) + k/d + (n-k)/d = n/d := by
  have h := congrArg (fun p : Polynomial ℤ => (normalizedFactors p).count (cyclotomic d ℤ))
    (gaussian_factorial n k hk)
  rw [normalizedFactors_mul (mul_ne_zero (gaussian_ne n k hk) (factorialQ_ne k)) (factorialQ_ne _),
    normalizedFactors_mul (gaussian_ne n k hk) (factorialQ_ne k),
    Multiset.count_add,Multiset.count_add] at h
  simpa only [factorial_factor_count] using h

end GaussianException

namespace GaussianException

theorem qInteger_ne (n : ℕ) (hn : 0<n) : qInteger n≠0 := by
  intro h
  have h' := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
  simp [qInteger,Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,hn] at h'

theorem qInteger_factor_shape (n : ℕ) (hn : 0<n) :
    ∀ p∈normalizedFactors (qInteger n), ∃ d, 2≤d ∧ d≤n ∧ p=cyclotomic d ℤ := by
  intro p hp
  rw [qInteger, ← prod_cyclotomic_eq_geom_sum hn ℤ] at hp
  have hh := (Multiset.count_pos.mpr hp)
  rw [factors_prod_count _ _ (fun i _ => cyclotomic_ne_zero i ℤ)] at hh
  obtain ⟨d,hd,hpos⟩ := Finset.sum_pos_iff_of_nonneg (fun i _ => Nat.zero_le _)|>.mp hh
  have hdiv := Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)
  have hdpos := Nat.pos_of_dvd_of_pos hdiv.1 hn
  rw [cyclotomic_factors d hdpos] at hpos
  have he := Multiset.mem_singleton.mp (Multiset.count_pos.mp hpos)
  exact ⟨d,by have hne := (Finset.mem_erase.mp hd).1; omega,Nat.le_of_dvd hn hdiv.1,he⟩

end GaussianException

namespace GaussianException

theorem denominator_dvd_iff (n k a b : ℕ) (hk : k≤n) (ha : 0<a) (hb : 0<b) :
    qInteger a*qInteger b ∣ gaussian n k ↔
      ∀ d : ℕ, 2≤d → d≤max a b →
        (if d∣a then 1 else 0)+(if d∣b then 1 else 0)+k/d+(n-k)/d≤n/d := by
  classical
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (mul_ne_zero (qInteger_ne a ha) (qInteger_ne b hb)) (gaussian_ne n k hk)]
  rw [normalizedFactors_mul (qInteger_ne a ha) (qInteger_ne b hb),Multiset.le_iff_count]
  constructor
  · intro h d hd hmax
    have hh := h (cyclotomic d ℤ)
    rw [Multiset.count_add,qInteger_factor_count a d ha,qInteger_factor_count b d hb] at hh
    have hg := gaussian_factor_count n k d hk
    by_cases hda : d∣a <;> by_cases hdb : d∣b <;> simp [Finset.mem_erase,Nat.mem_divisors,ha.ne',hb.ne',show d≠1 by omega,hda,hdb] at hh ⊢ <;> omega
  · intro h p
    rw [Multiset.count_add]
    by_cases hp : p ∈ normalizedFactors (qInteger a) ∨ p ∈ normalizedFactors (qInteger b)
    · obtain ⟨d,hd,hdmax,rfl⟩ : ∃ d,2≤d ∧ d≤max a b ∧ p=cyclotomic d ℤ := by
        rcases hp with hp|hp
        · obtain ⟨d,h1,h2,h3⟩ := qInteger_factor_shape a ha p hp
          exact ⟨d,h1,h2.trans (le_max_left _ _),h3⟩
        · obtain ⟨d,h1,h2,h3⟩ := qInteger_factor_shape b hb p hp
          exact ⟨d,h1,h2.trans (le_max_right _ _),h3⟩
      rw [qInteger_factor_count a d ha,qInteger_factor_count b d hb]
      have hg := gaussian_factor_count n k d hk
      have hh := h d hd hdmax
      by_cases hda : d∣a <;> by_cases hdb : d∣b <;> simp [Finset.mem_erase,Nat.mem_divisors,ha.ne',hb.ne',show d≠1 by omega,hda,hdb] at hh ⊢ <;> omega
    · push Not at hp
      rw [Multiset.count_eq_zero.mpr hp.1,Multiset.count_eq_zero.mpr hp.2,zero_add]
      exact Nat.zero_le _

end GaussianException
