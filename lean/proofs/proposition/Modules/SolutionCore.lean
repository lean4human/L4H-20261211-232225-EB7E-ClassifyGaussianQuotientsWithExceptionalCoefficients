import Quotient

open Polynomial Finset
open scoped BigOperators

namespace GaussianException

theorem criterion (n k a b : ℕ) (hk : k≤n) (ha : 1≤a) (hb : 1≤b) :
    let D := k*(n-k)-((a-1)+(b-1))
    let W := [a,b]++(List.range k).map (fun j => j+1)
    let O := [1,1]++(List.range k).map (fun j => n-k+j+1)
    (∃ P : Polynomial ℤ, gaussian n k=qInteger a*qInteger b*P ∧
      P.coeff 1= -1 ∧ P.coeff (P.natDegree-1)= -1 ∧
      ∀ t : ℕ, t≠1 → t≠P.natDegree-1 → 0≤P.coeff t) ↔
    (0<k ∧ k<n ∧ 2≤a ∧ 2≤b ∧ 2≤D ∧
      (∀ d : ℕ, 2≤d → d≤max a b →
        (if d∣a then 1 else 0)+(if d∣b then 1 else 0)+k/d+(n-k)/d≤n/d) ∧
      ∀ t : ℕ, 2≤t → t≤D/2 → 0≤differences O (representations W) t) := by
  dsimp only
  let D := k*(n-k)-((a-1)+(b-1))
  constructor
  · rintro ⟨P,hP,h1,h2,hpos⟩
    obtain ⟨hm,hc,hr,hd⟩ := quotient_properties n k a b hk ha hb P hP
    have hd2 : 2≤P.natDegree := by
      by_contra h
      by_cases hz : P.natDegree=0
      · have hz' := coeff_eq_zero_of_natDegree_lt (p := P) (n := 1) (by omega)
        omega
      · have hone : P.natDegree=1 := by omega
        have hlead := hm.leadingCoeff
        rw [leadingCoeff,hone,h1] at hlead
        norm_num at hlead
    have hkn : 0<k ∧ k<n := by
      by_contra h
      push Not at h
      have hz : k*(n-k)=0 := by
        by_cases he : k=0
        · simp [he]
        · have hke : k=n := by omega
          simp [hke]
      omega
    have hlin := quotient_linear n k a b hkn.1 hkn.2 ha hb P hP
    have hab : 2≤a ∧ 2≤b := by
      by_cases hA : 1<a <;> by_cases hB : 1<b <;> simp [hA,hB,h1] at hlin; all_goals omega
    have hD : P.natDegree=D := by dsimp [D]; omega
    refine ⟨hkn.1,hkn.2,hab.1,hab.2,by omega,
      (denominator_dvd_iff n k a b hk ha hb).mp ⟨P,hP⟩,?_⟩
    intro t ht htD
    rw [← quotient_coeff_formula n k a b hk ha hb P hP]
    apply hpos t (by omega)
    omega
  · rintro ⟨hk0,hkn,ha2,hb2,hD,hdvd,hpos⟩
    obtain ⟨P,hP⟩ := (denominator_dvd_iff n k a b hk ha hb).mpr hdvd
    obtain ⟨hm,hc,hr,hd⟩ := quotient_properties n k a b hk ha hb P hP
    have hdegree : P.natDegree=D := by dsimp [D]; omega
    have hlin := quotient_linear n k a b hk0 hkn ha hb P hP
    rw [ite_eq_left (by omega),ite_eq_left (by omega)] at hlin
    have h1 : P.coeff 1= -1 := by linarith
    have hrec (t : ℕ) (ht : t≤P.natDegree) : P.coeff (P.natDegree-t)=P.coeff t := by
      have h := congrArg (fun p : Polynomial ℤ => p.coeff t) hr
      simpa [coeff_reverse,revAt_le ht] using h
    have hD2 : 2≤P.natDegree := by omega
    refine ⟨P,hP,h1,(hrec 1 (by omega)).trans h1,?_⟩
    intro t ht1 ht2
    by_cases hgt : P.natDegree<t
    · rw [coeff_eq_zero_of_natDegree_lt hgt]
    · have htle : t≤P.natDegree := by omega
      let u := min t (P.natDegree-t)
      have hu : u≤D/2 := by dsimp [u]; omega
      have hcoeff : P.coeff t=P.coeff u := by
        unfold u
        by_cases h : t≤P.natDegree-t
        · rw [min_eq_left h]
        · rw [min_eq_right (by omega),hrec t htle]
      rw [hcoeff]
      by_cases hz : u=0
      · rw [hz,hc]; norm_num
      · have hge : 2≤u := by dsimp [u] at *; omega
        rw [quotient_coeff_formula n k a b hk ha hb P hP]
        exact hpos u hge hu

end GaussianException
