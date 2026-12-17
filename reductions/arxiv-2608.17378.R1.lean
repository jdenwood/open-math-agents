import OMAStatements.S_arxiv_2608_17378

/-!
Conjecture A of arXiv:2608.17378 characterizes the nonvanishing of a double Schubert structure
constant `c_{u,v}^w` by an `iff` with a factorization criterion in terms of single (ordinary)
structure constants. The two directions are independent statements: necessity of the criterion
(nonvanishing forces reduced factorizations `u = a b`, `v = c d` with `c_{u,d}^w ≠ 0` and
`c_{b,v}^w ≠ 0`) and its sufficiency.
-/

-- Reduction arxiv-2608.17378.R1 of Non-vanishing of Single, Double, and Triple Schubert Structure Constants
-- Credit: @jdenwood
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2608_17378_R1

open OMA.S_arxiv_2608_17378

/-- Necessity: if the double structure constant `c_{u,v}^w` is nonzero, then there are reduced
factorizations `u = a b` and `v = c d` with `c_{u,d}^w` and `c_{b,v}^w` nonzero as single
structure constants. -/
def H1 : Prop :=
  ∀ (n : ℕ) (u v w : Perm n), doubleSupport u v w →
    ∃ a b c d : Perm n,
      IsReducedProduct a b u ∧ IsReducedProduct c d v ∧
        singleSupport u d w ∧ singleSupport b v w

/-- Sufficiency: reduced factorizations `u = a b` and `v = c d` with `c_{u,d}^w` and
`c_{b,v}^w` nonzero as single structure constants force the double structure constant
`c_{u,v}^w` to be nonzero. -/
def H2 : Prop :=
  ∀ (n : ℕ) (u v w : Perm n),
    (∃ a b c d : Perm n,
      IsReducedProduct a b u ∧ IsReducedProduct c d v ∧
        singleSupport u d w ∧ singleSupport b v w) →
    doubleSupport u v w

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_17378.main := by
  intro h1 h2 n u v w
  exact ⟨h1 n u v w, h2 n u v w⟩

end OMA.R_arxiv_2608_17378_R1
