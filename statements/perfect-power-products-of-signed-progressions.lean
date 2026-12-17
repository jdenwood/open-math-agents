import Mathlib

/-!
# Perfect-power products of signed arithmetic progressions (Pratt, Conjecture 1.1)

Source: https://arxiv.org/abs/2611.33008 (Kyle Pratt, Conjecture 1.1; cf. Erdős Problem 672)

Let `k ≥ 4`, `ℓ ≥ 2` be integers and `n, d, y` nonzero integers with `d ≥ 1`, `gcd(n, d) = 1`,
such that `n (n + d) (n + 2d) ⋯ (n + (k-1)d) = y^ℓ`. Question: must one of the following hold?
* `(k, ℓ, n, d) = (4, 3, -9, 5)` or `(4, 3, -6, 5)`;
* `4 ∣ k` and `(ℓ, n, d) = (2, 1 - k, 2)`;
* `k` is an odd perfect square and `(ℓ, n, d) = (2, 2 - k, 2)`.

`main` states "yes". The product is `∏_{i < k} (n + i d)` over `ℤ`.
-/

namespace OMA.S_perfect_power_products_of_signed_progressions

/-- The product `n (n + d) ⋯ (n + (k-1) d)`. -/
def prog (k : ℕ) (n d : ℤ) : ℤ := ∏ i ∈ Finset.range k, (n + i * d)

/-- The exceptional solutions listed in the conjecture. -/
def Exceptional (k ℓ : ℕ) (n d : ℤ) : Prop :=
  (k = 4 ∧ ℓ = 3 ∧ n = -9 ∧ d = 5) ∨ (k = 4 ∧ ℓ = 3 ∧ n = -6 ∧ d = 5) ∨
  (4 ∣ k ∧ ℓ = 2 ∧ n = 1 - (k : ℤ) ∧ d = 2) ∨
  (Odd k ∧ IsSquare k ∧ ℓ = 2 ∧ n = 2 - (k : ℤ) ∧ d = 2)

/-- Sanity check: `(-6)(-1)(4)(9) = 6³` and `(-9)(-4)(1)(6) = 6³`. -/
example : prog 4 (-6) 5 = 6 ^ 3 ∧ prog 4 (-9) 5 = 6 ^ 3 := by
  decide

/-- Sanity check: `(-3)(-1)(1)(3) = 3²` (case `4 ∣ k`, `n = 1 - k`, `d = 2`) and
`(-7)(-5)⋯(7)(9) = (7·5·3·1)² · 9 = 315²` (case `k = 9`, `n = 2 - k`, `d = 2`). -/
example : prog 4 (-3) 2 = 3 ^ 2 ∧ prog 9 (-7) 2 = 315 ^ 2 := by
  decide

/-- Sanity check: a non-solution, `1·2·3·4 = 24` is not a square. -/
example : ¬ ∃ y : ℤ, prog 4 1 1 = y ^ 2 := by
  rintro ⟨y, hy⟩
  have h : prog 4 1 1 = 24 := by decide
  rw [h] at hy
  have hy' : y.natAbs ^ 2 = 24 := by
    have := congrArg Int.natAbs hy; simpa [Int.natAbs_pow] using this.symm
  have : y.natAbs ≤ 4 := by nlinarith
  interval_cases (y.natAbs) <;> omega

/-- **Pratt's Conjecture 1.1.** If `k ≥ 4`, `ℓ ≥ 2`, `n, d, y ≠ 0`, `d ≥ 1`, `gcd(n, d) = 1` and
`n (n + d) ⋯ (n + (k-1)d) = y^ℓ`, then `(k, ℓ, n, d)` is one of the listed exceptions. -/
theorem main : ∀ (k ℓ : ℕ) (n d y : ℤ), 4 ≤ k → 2 ≤ ℓ → n ≠ 0 → y ≠ 0 → 1 ≤ d →
    Int.gcd n d = 1 → prog k n d = y ^ ℓ → Exceptional k ℓ n d := by
  sorry

end OMA.S_perfect_power_products_of_signed_progressions
