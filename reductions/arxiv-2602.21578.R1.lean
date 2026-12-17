import OMAStatements.S_arxiv_2602_21578

/-!
Homan's Conjecture 1.1 (equivariant log concavity of `H^*(Conf(n, ℝᵈ))` as FI♯-modules) is
stated for both parities of the dimension `d`. In the target these are the two `Bool` cases of
`HasEquivariantInjection`:
* `true` (anticommuting generators of degree one) gives the Arnold presentation, `d = 2`;
* `false` (commuting generators of degree two) gives the Cohen presentation, `d = 3`.
The two cohomology rings differ (signs in the commutation relations and generator degrees), so
neither case implies the other, and each is its own step.
-/

-- Reduction arxiv-2602.21578.R1 of Equivariant log concavity and the $\operatorname{FI^\sharp}$-module structure on $H^i(\operatorname{Conf}(n,\mathbb{R}^d))$
-- Credit: @jdenwood
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2602_21578_R1

open OMA.S_arxiv_2602_21578

/-- The conjecture for the Arnold presentation (`d = 2`, anticommuting degree-one generators):
for `0 < i < j ≤ k < l` with `i + l = j + k`, there is an `Sₙ`-equivariant injection
`H₀(Hⁱ ⊗ Hˡ) → H₀(Hʲ ⊗ Hᵏ)` for every `n`. -/
def H1 : Prop :=
  ∀ i j k l : ℕ, 0 < i → i < j → j ≤ k → k < l → i + l = j + k →
    ∀ n : ℕ, HasEquivariantInjection true n i j k l

/-- The same for the Cohen presentation (`d = 3`, commuting degree-two generators). -/
def H2 : Prop :=
  ∀ i j k l : ℕ, 0 < i → i < j → j ≤ k → k < l → i + l = j + k →
    ∀ n : ℕ, HasEquivariantInjection false n i j k l

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2602_21578.main := by
  intro h1 h2 i j k l hi hij hjk hkl hs n
  exact ⟨h1 i j k l hi hij hjk hkl hs n, h2 i j k l hi hij hjk hkl hs n⟩

end OMA.R_arxiv_2602_21578_R1
