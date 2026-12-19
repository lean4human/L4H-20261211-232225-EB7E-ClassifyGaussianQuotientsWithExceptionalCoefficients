import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals

open Polynomial Finset
open scoped BigOperators

namespace GaussianException

noncomputable def qInteger (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ range n, X^j

noncomputable def gaussian (N k : ℕ) : Polynomial ℤ :=
  ∑ S ∈ (range N).powersetCard k, X^(∑ i ∈ S, i - k*(k-1)/2)

theorem gaussian_zero (N : ℕ) : gaussian N 0=1 := by
  simp [gaussian]

theorem gaussian_outside (N k : ℕ) (h : N<k) : gaussian N k=0 := by
  unfold gaussian
  rw [Finset.powersetCard_eq_empty.mpr]
  · simp
  · simpa using h

theorem subset_sum_min (S : Finset ℕ) : S.card*(S.card-1)/2≤∑ i ∈ S,i := by
  classical
  let e := S.orderEmbOfFin rfl
  have hinc (i : Fin S.card) : i.val≤e i := by
    induction h : i.val generalizing i with
    | zero => omega
    | succ j ih =>
      let p : Fin S.card := ⟨j,by omega⟩
      have hp : p<i := by change j<i.val; omega
      have hle := ih p rfl
      have ht := e.strictMono hp
      change e p<e i at ht
      omega
  have hsum := Finset.sum_le_sum (fun i (_ : i∈(univ : Finset (Fin S.card))) => hinc i)
  have he : (∑ i : Fin S.card, e i)=∑ i ∈ S,i := by
    calc
      _ = ∑ i ∈ univ.image e,i := (Finset.sum_image (fun a _ b _ h => e.injective h)).symm
      _ = _ := by rw [S.image_orderEmbOfFin_univ rfl]
  rw [he] at hsum
  rw [← Finset.sum_range_id,← Fin.sum_univ_eq_sum_range]
  exact hsum

end GaussianException

namespace GaussianException

open Polynomial Finset
open scoped BigOperators

theorem triangular_succ (k : ℕ) :
    (k+1)*k/2 = k*(k-1)/2+k := by
  cases k with
  | zero => simp
  | succ k =>
    have h : (k+2)*(k+1)= (k+1)*k+2*(k+1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by decide : 0<2)]
    simp

theorem gaussian_pascal (N k : ℕ) (hk : k≤N) :
    gaussian (N+1) (k+1) = gaussian N (k+1) + X^(N-k)*gaussian N k := by
  classical
  unfold gaussian
  rw [Finset.range_add_one, Finset.powersetCard_succ_insert (by simp)]
  have hd : Disjoint ((range N).powersetCard (k+1)) (((range N).powersetCard k).image (insert N)) := by
    apply Finset.disjoint_left.mpr
    intro S hS hT
    have hn : N∉S := fun h => (Nat.lt_irrefl N) (Finset.mem_range.mp ((Finset.mem_powersetCard.mp hS).1 h))
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hT
    simp at hn
  rw [Finset.sum_union hd,Finset.sum_image]
  · rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro S hS
    have h := Finset.mem_powersetCard.mp hS
    have hn : N∉S := fun h' => (Nat.lt_irrefl N) (Finset.mem_range.mp (h.1 h'))
    have hmin := subset_sum_min S
    rw [h.2] at hmin
    rw [Finset.sum_insert hn, Nat.add_sub_cancel, triangular_succ, ← pow_add]
    congr 1
    omega
  · intro S hS T hT he
    have hs : N∉S := fun h => (Nat.lt_irrefl N) (Finset.mem_range.mp ((Finset.mem_powersetCard.mp hS).1 h))
    have ht : N∉T := fun h => (Nat.lt_irrefl N) (Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT).1 h))
    have hh := congrArg (fun U : Finset ℕ => U.erase N) he
    simpa [hs,ht] using hh

end GaussianException

namespace GaussianException

open Polynomial Finset
open scoped BigOperators

noncomputable def factorialQ (n : ℕ) : Polynomial ℤ := ∏ j ∈ range n, (1-X^(j+1))

theorem factorialQ_succ (n : ℕ) : factorialQ (n+1)=factorialQ n*(1-X^(n+1)) := by
  unfold factorialQ
  rw [Finset.prod_range_succ]

theorem factorialQ_ne (n : ℕ) : factorialQ n≠0 := by
  unfold factorialQ
  apply Finset.prod_ne_zero_iff.mpr
  intro j _ h
  have h' := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
  simp at h'

theorem gaussian_diagonal (n : ℕ) : gaussian n n=1 := by
  unfold gaussian
  have h : (range n).powersetCard n = {range n} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.mem_singleton]
    constructor
    · rintro ⟨ha,hb⟩
      exact Finset.eq_of_subset_of_card_le ha (by simp [hb])
    · rintro rfl
      simp
  rw [h, Finset.sum_singleton,Finset.sum_range_id,Nat.sub_self,pow_zero]

theorem gaussian_factorial (n k : ℕ) (hk : k≤n) :
    gaussian n k * factorialQ k * factorialQ (n-k)=factorialQ n := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by omega
    subst k
    simp [gaussian_zero,factorialQ]
  | succ n ih =>
    rcases k with _|k
    · simp [gaussian_zero,factorialQ]
    by_cases hkn : k=n
    · subst k
      simp [gaussian_diagonal,factorialQ]
    · have hk' : k<n := by omega
      rw [gaussian_pascal n k hk'.le]
      have h1 := ih (k+1) (by omega)
      have h2 := ih k hk'.le
      have hm : n+1-(k+1)=n-k := by omega
      have hm' : n-k=(n-(k+1))+1 := by omega
      rw [hm,add_mul,add_mul, factorialQ_succ k]
      calc
        _ = (gaussian n (k+1)*factorialQ (k+1)*factorialQ (n-(k+1)))*(1-X^(n-k)) +
              X^(n-k)*(gaussian n k*factorialQ k*factorialQ (n-k))*(1-X^(k+1)) := by
            rw [show factorialQ (n-k)=factorialQ (n-(k+1))*(1-X^(n-k)) by rw [hm',factorialQ_succ]]
            rw [factorialQ_succ]
            ring
        _ = _ := by
          rw [h1,h2,factorialQ_succ]
          have hh : n-k+(k+1)=n+1 := by omega
          rw [← hh,pow_add]
          ring

end GaussianException

namespace GaussianException

open Polynomial Finset
open scoped BigOperators

theorem factorialQ_add (m k : ℕ) :
    factorialQ (m+k)=factorialQ m*(∏ j ∈ range k, (1-X^(m+j+1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,factorialQ_succ,ih,Finset.prod_range_succ]
    ring

theorem gaussian_product (n k : ℕ) (hk : k≤n) :
    gaussian n k * factorialQ k = ∏ j ∈ range k, (1-X^(n-k+j+1)) := by
  apply (mul_left_inj' (factorialQ_ne (n-k))).mp
  rw [gaussian_factorial n k hk]
  have h := factorialQ_add (n-k) k
  rw [Nat.sub_add_cancel hk] at h
  rw [h,mul_comm]

end GaussianException
