import OMAStatements.S_arxiv_1906_07058

/-!
Conjecture 5.6 of arXiv:1906.07058 says that for an irreducible Artin group of FC type the
parabolic complex (here its one-skeleton) is an unbounded hyperbolic space.  The two halves,
unbounded diameter and Gromov hyperbolicity, are proved by different methods and are separate
steps.
-/

-- Reduction arxiv-1906.07058.R1
-- Credit: @jdenwood
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_1906_07058_R1

open OMA.S_arxiv_1906_07058

/-- Unboundedness: for an irreducible FC-type Coxeter matrix on a finite set of at least two
generators, the parabolic graph of the Artin group has vertices at arbitrarily large distance. -/
def H1 : Prop :=
  ∀ (S : Type) [Finite S] [Nontrivial S] (M : CoxeterMatrix S),
    Irreducible M → IsFC M →
      ∀ N : ℕ, ∃ p q : Vertex M, (N : ℕ∞) < (parabolicGraph M).edist p q

/-- Hyperbolicity: in the same setting, the parabolic graph satisfies a uniform Gromov
four-point condition. -/
def H2 : Prop :=
  ∀ (S : Type) [Finite S] [Nontrivial S] (M : CoxeterMatrix S),
    Irreducible M → IsFC M → FourPointHyperbolic (parabolicGraph M)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1906_07058.main := by
  intro h1 h2 S _ _ M hirr hfc
  exact ⟨h1 S M hirr hfc, h2 S M hirr hfc⟩

end OMA.R_arxiv_1906_07058_R1
