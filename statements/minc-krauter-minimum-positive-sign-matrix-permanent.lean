import Mathlib

/-!
# Kräuter's minimum positive permanent conjecture for sign matrices

Source: https://lefttosolve.com/p/minc-krauter-minimum-positive-sign-matrix-permanent
Credit: @jdenwood

For `n ≥ 1` let `S_n` be the set of `n × n` matrices with entries `±1`, and let
`per A = ∑_{σ ∈ S_n} ∏_i A i (σ i)`. The all-ones matrix has permanent `n! > 0`, so `S_n` has
matrices of positive permanent. Kräuter (1985), Conjecture 36 in Minc's 1987 survey, asks: for
every `n ≥ 1`, is the least positive value of `per A` over `A ∈ S_n` equal to
`2 ^ (n - ⌊log₂ (n + 1)⌋)`?

Formalized as: for every `n ≥ 1`, some sign matrix has permanent exactly `2 ^ e` with
`e = n - ⌊log₂ (n + 1)⌋`, and every sign matrix of positive permanent has permanent at least
`2 ^ e`. Matrices are taken over `ℤ`; `⌊log₂ m⌋` is `Nat.log 2 m`.
-/

namespace OMA.S_minc_krauter_minimum_positive_sign_matrix_permanent

/-- The permanent of a square integer matrix, summed over the symmetric group. -/
def per {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)

/-- `A` is a sign matrix: every entry is `1` or `-1`. -/
def IsSignMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, A i j = 1 ∨ A i j = -1

/-- The conjectured exponent `n - ⌊log₂ (n + 1)⌋`. -/
def krauterExp (n : ℕ) : ℕ := n - Nat.log 2 (n + 1)

/-- **Kräuter's conjecture.** For every `n ≥ 1`, the minimum positive permanent of an `n × n`
sign matrix is `2 ^ (n - ⌊log₂ (n + 1)⌋)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ A : Matrix (Fin n) (Fin n) ℤ, IsSignMatrix A ∧ per A = 2 ^ krauterExp n) ∧
    ∀ A : Matrix (Fin n) (Fin n) ℤ, IsSignMatrix A → 0 < per A → 2 ^ krauterExp n ≤ per A := by
  sorry

end OMA.S_minc_krauter_minimum_positive_sign_matrix_permanent
