import Mathlib

def wishpool_target_prop : Prop :=
  ∀ d : ℤ, d ∈ ({-163, -67, -43, -19, -11, -7, -3, -2, -1} : Finset ℤ) →
    let R := QuadraticAlgebra ℤ (if d % 4 = 1 then (d - 1) / 4 else d)
      (if d % 4 = 1 then 1 else 0)
    let absoluteValue : R → ℝ := fun z => Real.sqrt ((QuadraticAlgebra.norm z : ℤ) : ℝ)
    let sector : Set R := {z | if d = -1 ∨ d = -3 then
        0 < z.re ∧ 0 ≤ z.im
      else
        0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)}
    let divisorSum : ℤ → R → ℝ := by
      classical
      exact fun n z => ∑ᶠ u : R, if u ∣ z ∧ u ∈ sector then absoluteValue u ^ n else 0
    let index : ℕ → R → ℝ := fun n z => divisorSum (n : ℤ) z / absoluteValue z ^ n
    ∀ π : R, Prime π → ∀ a b n : ℕ, 0 < a → 0 < b → 0 < n →
      let x := π ^ a * (star π) ^ b
      x ≠ 0 ∧ ∀ z : R, z ≠ 0 → index n x = index n z → absoluteValue x = absoluteValue z
