import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Fin

open Finset
open scoped BigOperators

namespace GaussianException

abbrev PS := PowerSeries ℤ

def geom (w : ℕ) : PS := PowerSeries.mk fun t => if w ∣ t then 1 else 0

theorem coeff_shift (p : PS) (h t : ℕ) :
    PowerSeries.coeff t (PowerSeries.X^h * p) =
      if h≤t then PowerSeries.coeff (t-h) p else 0 := by
  by_cases ht : h≤t
  · rw [ite_eq_left ht]
    have he : t-h+h=t := Nat.sub_add_cancel ht
    calc
      _ = PowerSeries.coeff (t-h+h) (PowerSeries.X^h*p) := congrArg (fun n => PowerSeries.coeff n (PowerSeries.X^h*p)) he.symm
      _ = _ := PowerSeries.coeff_X_pow_mul p h (t-h)
  · rw [ite_eq_right ht,PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hi
    rw [PowerSeries.coeff_X_pow,ite_eq_right,zero_mul]
    have hs := Finset.mem_antidiagonal.mp hi
    omega

theorem geom_inverse (w : ℕ) (hw : 0<w) :
    (1-PowerSeries.X^w)*geom w=1 := by
  ext t
  rw [sub_mul,one_mul,map_sub,coeff_shift]
  simp only [geom,PowerSeries.coeff_mk]
  by_cases ht : w≤t
  · rw [ite_eq_left ht]
    have hd : w ∣ t ↔ w ∣ t-w := by
      constructor
      · intro h
        exact Nat.dvd_sub h (dvd_refl _)
      · intro h
        have he := dvd_add h (dvd_refl w)
        rwa [Nat.sub_add_cancel ht] at he
    have hn : t≠0 := by omega
    by_cases hh : w∣t
    · simp [hh,hd.mp hh,PowerSeries.coeff_one,hn]
    · have hh' : ¬w∣t-w := fun h => hh (hd.mpr h)
      simp [hh,hh',PowerSeries.coeff_one,hn]
  · have hd : (w ∣ t) ↔ t=0 := by
      constructor
      · rintro ⟨q,hq⟩
        by_contra hn
        have hqpos : 0<q := by
          by_contra h
          have hz : q=0 := by omega
          simp [hz] at hq
          exact hn hq
        have hh := Nat.mul_le_mul_left w hqpos
        simp only [Nat.mul_one] at hh
        omega
      · rintro rfl
        exact dvd_zero _
    rw [ite_eq_right ht,sub_zero,PowerSeries.coeff_one]
    by_cases hz : t=0
    · simp [hz]
    · have hnd : ¬w∣t := fun h => hz (hd.mp h)
      simp [hz,hnd]
 
end GaussianException

namespace GaussianException

open Finset
open scoped BigOperators

def representations (weights : List ℕ) : ℕ → ℤ :=
  weights.foldr
    (fun weight previous t =>
      ∑ u ∈ range (t+1), if u*weight≤t then previous (t-u*weight) else 0)
    (fun t => if t=0 then 1 else 0)

def differences (offsets : List ℕ) (f : ℕ → ℤ) : ℕ → ℤ :=
  offsets.foldr (fun offset previous t => previous t - (if offset≤t then previous (t-offset) else 0)) f

theorem differences_coeff (offsets : List ℕ) (p : PS) (t : ℕ) :
    differences offsets (fun i => PowerSeries.coeff i p) t =
      PowerSeries.coeff t ((offsets.map (fun h => 1-PowerSeries.X^h)).prod*p) := by
  induction offsets generalizing t with
  | nil => simp [differences]
  | cons h rest ih =>
    simp only [differences,List.foldr_cons,List.map_cons,List.prod_cons,mul_assoc,sub_mul,one_mul,map_sub,coeff_shift]
    change differences rest (fun i => PowerSeries.coeff i p) t -
      (if h≤t then differences rest (fun i => PowerSeries.coeff i p) (t-h) else 0) = _
    rw [ih,ih]

end GaussianException

namespace GaussianException

open Finset
open scoped BigOperators

theorem geom_mul_coeff (w : ℕ) (hw : 0<w) (p : PS) (t : ℕ) :
    PowerSeries.coeff t (geom w*p) =
      ∑ u ∈ range (t+1), if u*w≤t then PowerSeries.coeff (t-u*w) p else 0 := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (geom w)*PowerSeries.coeff j p)]
  simp only [geom,PowerSeries.coeff_mk,ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter,← Finset.sum_filter]
  apply Finset.sum_bij (fun i hi => i/w)
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hdiv := Nat.div_mul_cancel hi'.2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr ((Nat.div_le_self _ _).trans_lt (Finset.mem_range.mp hi'.1)), by have hh := Finset.mem_range.mp hi'.1; omega⟩
  · intro i hi j hj he
    have hii := Nat.div_mul_cancel (Finset.mem_filter.mp hi).2
    have hjj := Nat.div_mul_cancel (Finset.mem_filter.mp hj).2
    rw [he] at hii
    omega
  · intro u hu
    have hu' := Finset.mem_filter.mp hu
    refine ⟨u*w,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),dvd_mul_left _ _⟩,?_⟩
    exact Nat.mul_div_cancel _ hw
  · intro i hi
    rw [Nat.div_mul_cancel (Finset.mem_filter.mp hi).2]

theorem representations_coeff (weights : List ℕ) (h : ∀ w∈weights, 0<w) (t : ℕ) :
    representations weights t = PowerSeries.coeff t ((weights.map geom).prod) := by
  induction weights generalizing t with
  | nil => simp [representations,PowerSeries.coeff_one]
  | cons w ws ih =>
    simp only [representations,List.foldr_cons,List.map_cons,List.prod_cons]
    rw [geom_mul_coeff w (h w (by simp))]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u*w≤t
    · simp only [ite_eq_left hu]
      exact ih (fun d hd => h d (by simp [hd])) _
    · simp [hu]

end GaussianException

namespace GaussianException

theorem geom_products_inverse (weights : List ℕ) (h : ∀ w∈weights, 0<w) :
    (weights.map (fun w => 1-(PowerSeries.X:PS)^w)).prod*(weights.map geom).prod=1 := by
  induction weights with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons,List.prod_cons]
    calc
      _ = ((1-PowerSeries.X^w)*geom w)*((ws.map (fun w => 1-PowerSeries.X^w)).prod*(ws.map geom).prod) := by ring
      _ = 1 := by rw [geom_inverse w (h w (by simp)),ih (fun d hd => h d (by simp [hd])),one_mul]

theorem count_diff_coeff (weights offsets : List ℕ) (h : ∀ w∈weights, 0<w) (t : ℕ) :
    differences offsets (representations weights) t =
      PowerSeries.coeff t ((offsets.map (fun h => 1-PowerSeries.X^h)).prod*(weights.map geom).prod) := by
  have hh : representations weights = fun i => PowerSeries.coeff i ((weights.map geom).prod) :=
    funext (representations_coeff weights h)
  rw [hh,differences_coeff]

end GaussianException
