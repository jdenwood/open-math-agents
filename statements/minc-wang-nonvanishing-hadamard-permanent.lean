import Mathlib

/-!
# Nonvanishing of the permanent of Hadamard matrices of order greater than two

Source: https://lefttosolve.com/p/minc-wang-nonvanishing-hadamard-permanent
Credit: @jdenwood

An `n × n` matrix `H` with entries `±1` is a Hadamard matrix when `H Hᵀ = n I`. The permanent is
`per H = ∑_{σ ∈ S_n} ∏_i H i (σ i)`. Wang (1974), Problem 5 in Minc's *Permanents* (1978), asks:
for every `n > 2`, is the permanent of every `n × n` Hadamard matrix nonzero? (At `n = 2` the
matrix with rows `(1, 1)`, `(1, -1)` has permanent `0`.)

Matrices are taken over `ℤ`; indices are `Fin n`.
-/

namespace OMA.S_minc_wang_nonvanishing_hadamard_permanent

/-- The permanent of a square integer matrix, summed over the symmetric group. -/
def per {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)

/-- `H` is an `n × n` Hadamard matrix: entries `±1` and `H Hᵀ = n I`. -/
def IsHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * H.transpose = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- **Wang's problem.** For every `n > 2`, every `n × n` Hadamard matrix has nonzero permanent. -/
theorem main : ∀ n : ℕ, 2 < n → ∀ H : Matrix (Fin n) (Fin n) ℤ, IsHadamard H → per H ≠ 0 := by
  sorry

end OMA.S_minc_wang_nonvanishing_hadamard_permanent
