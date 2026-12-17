import OMAStatements.S_arxiv_1802_07309

/-!
Conjecture 1 of El Alaoui–Jordan asserts asymptotic normality of the log-likelihood ratio
`log L(Y; β)` both under the null `ℙ_0` and under the spiked law `ℙ_β`.  The two halves are of
very different nature:

* `H1` is the genuinely open part: under the null, `log L ⇝ N(¼ log(1-αβ²), -½ log(1-αβ²))`
  on the interior of `Γ`.
* `H2` is Le Cam's third lemma specialised to this model: since `L` is the density
  `dℙ_β/dℙ_0`, any limit `N(-σ²/2, σ²)` of `log L` under the null transfers to the limit
  `N(σ²/2, σ²)` under the alternative.  It concerns no replica formula at all and holds for
  every `α` (when `log(1-αβ²) > 0` its premise is impossible, since `𝔼_0 L = 1`).

The interior of `Γ` lies in `β > 0`, which is all `main` needs to combine them.
-/

-- Reduction arxiv-1802.07309.R1 of Detection limits in the high-dimensional spiked rectangular model
-- Credit: @jdenwood
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_1802_07309_R1

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_arxiv_1802_07309

/-- Null-law fluctuations: on the interior of `Γ`, with `M/N → α`, the log-likelihood ratio
under `ℙ_0` converges in distribution to `N(¼ log(1-αβ²), -½ log(1-αβ²))`. -/
def H1 : Prop :=
  ∀ (Pu Pv : Measure ℝ), IsAdmissiblePrior Pu → IsAdmissiblePrior Pv →
    ∀ α β : ℝ, (α, β) ∈ interior (Gamma Pu Pv) →
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        ∀ f : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun N : ℕ => ∫ Y, f (Real.log (likelihoodRatio Pu Pv β N (M N) Y))
              ∂(nullLaw N (M N))) atTop
            (𝓝 (∫ x, f x ∂(gaussianReal (1 / 4 * Real.log (1 - α * β ^ 2))
              (Real.toNNReal (-(1 / 2) * Real.log (1 - α * β ^ 2))))))

/-- Le Cam's third lemma for the spiked rectangular model: for admissible priors, `β > 0`, any
`α` and any sequence `M`, if under `ℙ_0` the log-likelihood ratio converges in distribution to
`N(¼ log(1-αβ²), -½ log(1-αβ²))`, then under `ℙ_β` it converges to
`N(-¼ log(1-αβ²), -½ log(1-αβ²))`. -/
def H2 : Prop :=
  ∀ (Pu Pv : Measure ℝ), IsAdmissiblePrior Pu → IsAdmissiblePrior Pv →
    ∀ α β : ℝ, 0 < β → ∀ M : ℕ → ℕ,
      (∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun N : ℕ => ∫ Y, f (Real.log (likelihoodRatio Pu Pv β N (M N) Y))
            ∂(nullLaw N (M N))) atTop
          (𝓝 (∫ x, f x ∂(gaussianReal (1 / 4 * Real.log (1 - α * β ^ 2))
            (Real.toNNReal (-(1 / 2) * Real.log (1 - α * β ^ 2))))))) →
      ∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun N : ℕ => ∫ Y, f (Real.log (likelihoodRatio Pu Pv β N (M N) Y))
            ∂(spikedLaw Pu Pv β N (M N))) atTop
          (𝓝 (∫ x, f x ∂(gaussianReal (-(1 / 4) * Real.log (1 - α * β ^ 2))
            (Real.toNNReal (-(1 / 2) * Real.log (1 - α * β ^ 2))))))

/-- Points of the interior of `Γ` have `β > 0`. -/
lemma pos_of_mem_interior {Pu Pv : Measure ℝ} {α β : ℝ}
    (h : (α, β) ∈ interior (Gamma Pu Pv)) : 0 < β := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  have hβ : 0 ≤ β := (hball (Metric.mem_ball_self hε)).2.1
  by_contra hneg
  have hβ0 : β = 0 := le_antisymm (not_lt.mp hneg) hβ
  have hmem : ((α, -(ε / 2)) : ℝ × ℝ) ∈ Metric.ball (α, β) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, hβ0, dist_self, Real.dist_eq]
    rw [show -(ε / 2) - 0 = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    rw [max_eq_right (half_pos hε).le]
    linarith
  have := (hball hmem).2.1
  simp only at this
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1802_07309.main := by
  intro h1 h2 Pu Pv hPu hPv α β hint M hM f
  exact ⟨h1 Pu Pv hPu hPv α β hint M hM f,
    h2 Pu Pv hPu hPv α β (pos_of_mem_interior hint) M (h1 Pu Pv hPu hPv α β hint M hM) f⟩

end OMA.R_arxiv_1802_07309_R1
