import OMAStatements.S_wp_new_mersenne_conjecture

/-!
The new Mersenne conjecture says that, for odd `p`, any two of the three conditions
(special form, `2^p - 1` prime, `(2^p + 1)/3` prime) imply the third.  It is the
conjunction of three independent implications, one for each choice of the missing
condition, so each becomes its own step.
-/

-- Reduction wp-new-mersenne-conjecture.R1 of New Mersenne conjecture
-- Credit: @jdenwood
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_new_mersenne_conjecture_R1

open OMA.S_wp_new_mersenne_conjecture

/-- For odd `p` of the special form `2^k ± 1` or `4^k ± 3`, if `2^p - 1` is prime then
`(2^p + 1)/3` is prime. -/
def H1 : Prop :=
  ∀ p : ℕ, Odd p → OfMersenneLikeForm p → MersennePrimality p → FermatQuotientPrimality p

/-- For odd `p` of the special form `2^k ± 1` or `4^k ± 3`, if `(2^p + 1)/3` is prime then
`2^p - 1` is prime. -/
def H2 : Prop :=
  ∀ p : ℕ, Odd p → OfMersenneLikeForm p → FermatQuotientPrimality p → MersennePrimality p

/-- For odd `p`, if both `2^p - 1` and `(2^p + 1)/3` are prime then `p` has the special form
`2^k ± 1` or `4^k ± 3`. -/
def H3 : Prop :=
  ∀ p : ℕ, Odd p → MersennePrimality p → FermatQuotientPrimality p → OfMersenneLikeForm p

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_new_mersenne_conjecture.main := by
  intro h1 h2 h3 p hp
  exact ⟨fun h => h1 p hp h.1 h.2, fun h => h2 p hp h.1 h.2, fun h => h3 p hp h.1 h.2⟩

end OMA.R_wp_new_mersenne_conjecture_R1
