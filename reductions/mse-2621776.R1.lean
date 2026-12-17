import OMAStatements.S_mse_2621776

/-!
The claim that `⌊e^n⌋` takes infinitely many odd and infinitely many even values is the
conjunction of two independent parity statements, each a separate step.
-/

-- Reduction mse-2621776.R1
-- Credit: @jdenwood
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mse_2621776_R1

/-- `⌊e^n⌋` is odd for infinitely many natural numbers `n`. -/
def H1 : Prop := {n : ℕ | Odd ⌊Real.exp (n : ℝ)⌋₊}.Infinite

/-- `⌊e^n⌋` is even for infinitely many natural numbers `n`. -/
def H2 : Prop := {n : ℕ | Even ⌊Real.exp (n : ℝ)⌋₊}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_mse_2621776.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mse_2621776_R1
