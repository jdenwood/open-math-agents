import Mathlib

/-!
# Is every positive integer a sum `x² + 2y² + z³ + 8ᵏ`? (Sun)

Source: https://oeis.org/A280153 (part (ii) of Zhi-Wei Sun's conjecture, 2016)

Question: can every positive integer `n` be written as `n = x² + 2y² + z³ + 8ᵏ` with
nonnegative integers `x, y, z, k`? Here `8⁰ = 1` and any of `x, y, z` may be zero.

`main` states the conjecture ("yes"); a disproof exhibits a positive integer with no such
representation.
-/

namespace OMA.S_squares_cube_and_power_of_eight_representation

/-- `n` is of the form `x² + 2y² + z³ + 8ᵏ` with `x y z k : ℕ`. -/
def Representable (n : ℕ) : Prop :=
  ∃ x y z k : ℕ, n = x ^ 2 + 2 * y ^ 2 + z ^ 3 + 8 ^ k

/-- Sanity check: `0` is not representable (`8ᵏ ≥ 1`). -/
example : ¬ Representable 0 := by
  rintro ⟨x, y, z, k, h⟩
  have := Nat.one_le_pow k 8 (by norm_num)
  omega

/-- Sanity check: `23 = 2² + 2·3² + 0³ + 8⁰`. -/
example : Representable 23 := ⟨2, 3, 0, 0, by norm_num⟩

/-- **Sun's conjecture (OEIS A280153, part (ii)).** Every positive integer is of the form
`x² + 2y² + z³ + 8ᵏ` with nonnegative integers `x, y, z, k`. -/
theorem main : ∀ n : ℕ, 0 < n → Representable n := by
  sorry

end OMA.S_squares_cube_and_power_of_eight_representation
