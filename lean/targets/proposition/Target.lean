import Mathlib

def wishpool_target_prop : Prop :=
  let qInteger (n : ℕ) : Polynomial ℤ :=
    Finset.sum (Finset.range n) fun j => (Polynomial.X : Polynomial ℤ) ^ j
  let gaussian (N k : ℕ) : Polynomial ℤ :=
    Finset.sum (Finset.powersetCard k (Finset.range N)) fun subset =>
      (Polynomial.X : Polynomial ℤ) ^ (Finset.sum subset id - k * (k - 1) / 2)
  let countRepresentations (weights : List ℕ) : ℕ → ℤ :=
    weights.foldr
      (fun weight previous t =>
        Finset.sum (Finset.range (t + 1)) fun u =>
          if u * weight ≤ t then previous (t - u * weight) else 0)
      (fun t => if t = 0 then 1 else 0)
  let takeDifferences (offsets : List ℕ) (f : ℕ → ℤ) : ℕ → ℤ :=
    offsets.foldr
      (fun offset previous t =>
        previous t - (if offset ≤ t then previous (t - offset) else 0))
      f
  ∀ N k a b : ℕ, k ≤ N → 1 ≤ a → 1 ≤ b →
    let D := k * (N - k) - ((a - 1) + (b - 1))
    let weights := [a, b] ++ (List.range k).map (fun j => j + 1)
    let offsets := [1, 1] ++ (List.range k).map (fun j => N - k + j + 1)
    (∃ P : Polynomial ℤ,
      gaussian N k = qInteger a * qInteger b * P ∧
      P.coeff 1 = -1 ∧ P.coeff (P.natDegree - 1) = -1 ∧
      ∀ t : ℕ, t ≠ 1 → t ≠ P.natDegree - 1 → 0 ≤ P.coeff t) ↔
    (0 < k ∧ k < N ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ D ∧
      (∀ d : ℕ, 2 ≤ d → d ≤ max a b →
        (if d ∣ a then 1 else 0) + (if d ∣ b then 1 else 0) +
          k / d + (N - k) / d ≤ N / d) ∧
      ∀ t : ℕ, 2 ≤ t → t ≤ D / 2 →
        0 ≤ takeDifferences offsets (countRepresentations weights) t)
