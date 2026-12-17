import Mathlib

/-!
# Monotonicity of the normalized minimum permanent (Minc, Conjecture 6)

Source: https://yair-lavi.com/mincs-list/conjecture-6/ (Marcus–Minc 1965; Minc's Conjecture 6)

For `1 ≤ k ≤ v` let `Λᵥᵏ` be the set of `v × v` `(0,1)`-matrices with every row and column sum
equal to `k`, and `m̃(v, k) = min_{A ∈ Λᵥᵏ} per(A / k) = k⁻ᵛ · min_{A ∈ Λᵥᵏ} per(A)`.
Question: for every `v ≥ 2` and `1 ≤ k < v`, is `m̃(v, k + 1) ≤ m̃(v, k)`?

Formalization: matrices are `Fin v → Fin v → ℕ` with entries `≤ 1`. Since `Λᵥᵏ` is finite and
nonempty, `m̃(v, k + 1) ≤ m̃(v, k)` says exactly that for every `A ∈ Λᵥᵏ` there is
`B ∈ Λᵥᵏ⁺¹` with `per(B) / (k+1)ᵛ ≤ per(A) / kᵛ`; `main` states this with the denominators
cleared, `per(B) · kᵛ ≤ per(A) · (k+1)ᵛ`, in `ℕ`.
-/

namespace OMA.S_minc_normalized_minimum_permanent_monotonicity

open Matrix

/-- `A ∈ Λᵥᵏ`: a `(0,1)`-matrix with every row sum and every column sum equal to `k`. -/
def InLambda (v k : ℕ) (A : Matrix (Fin v) (Fin v) ℕ) : Prop :=
  (∀ i j, A i j ≤ 1) ∧ (∀ i, ∑ j, A i j = k) ∧ ∀ j, ∑ i, A i j = k

/-- Sanity check: `I₂ ∈ Λ₂¹` with permanent `1`, and the all-ones matrix is in `Λ₂²` with
permanent `2`; so `m̃(2,1) = 1` and `m̃(2,2) = 2/4`, and `2 · 1² ≤ 1 · 2²` as `main` needs. -/
example : InLambda 2 1 1 ∧ (1 : Matrix (Fin 2) (Fin 2) ℕ).permanent = 1 ∧
    InLambda 2 2 (Matrix.of fun _ _ => 1) ∧
    (Matrix.of fun _ _ => (1 : ℕ) : Matrix (Fin 2) (Fin 2) ℕ).permanent = 2 := by
  refine ⟨⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, Matrix.permanent_one,
    ⟨fun i j => le_rfl, fun i => by simp, fun j => by simp⟩, ?_⟩
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply]
  · simp [Matrix.permanent, Fintype.card_perm]

/-- Sanity check: `2 • I₂` is not a `(0,1)`-matrix, so it is not in `Λ₂²`. -/
example : ¬ InLambda 2 2 (2 • (1 : Matrix (Fin 2) (Fin 2) ℕ)) := by
  rintro ⟨h, -, -⟩
  have := h 0 0
  simp at this

/-- **Minc's Conjecture 6.** For every `v ≥ 2` and `1 ≤ k < v`, `m̃(v, k + 1) ≤ m̃(v, k)`:
for every `A ∈ Λᵥᵏ` there is `B ∈ Λᵥᵏ⁺¹` with `per(B)/(k+1)ᵛ ≤ per(A)/kᵛ`. -/
theorem main : ∀ v k : ℕ, 2 ≤ v → 1 ≤ k → k < v →
    ∀ A : Matrix (Fin v) (Fin v) ℕ, InLambda v k A →
      ∃ B : Matrix (Fin v) (Fin v) ℕ, InLambda v (k + 1) B ∧
        B.permanent * k ^ v ≤ A.permanent * (k + 1) ^ v := by
  sorry

end OMA.S_minc_normalized_minimum_permanent_monotonicity
