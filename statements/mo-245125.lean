import Mathlib

/-!
# Variants of the Angel problem

Source: https://mathoverflow.net/questions/245125
Credit: @jdenwood

The asker (Paul Burchett) considers Conway's Angel problem on the 3-D board `ℤ³`, where one
step of the angel changes up to three coordinates, each by `±1` (a 3-D chess king step), and the
angel of power `k` may make up to `k` such steps per turn, leaping over removed cells but not
ending on one. He generalises the devil so that it removes `m` cells per turn ("fractional
power" `k / m`), and remarks that the case where the devil removes strictly more cells than the
angel's power (`m > k`, fractional power `< 1`) gives an open problem. His question is whether
such fractional powers have been studied in dimensions other than two; the mathematical content
is the yes/no question whether the 3-D angel can still win with fractional power below one.

Conventions (standard for the Angel problem; the source fixes the rest):
* Board `ℤ³`, written `Fin 3 → ℤ`; the angel starts at the origin.
* Each round the devil first removes a finite set of at most `m` cells, not containing the
  angel's current cell ("up to `m`" is the same as "exactly `m`": extra removals never help the
  angel). Then the angel must fly to a cell `q ≠ p` with `|q i - p i| ≤ k` for every coordinate
  `i` (that is, reachable by at most `k` king steps, leaping allowed) that has not been removed.
  Letting the devil move first is harmless: by translation invariance the game where the angel
  moves first from a clean board is the same game started from the angel's first landing cell.
* The devil wins iff at some turn the angel has no legal move; otherwise the angel wins.
  Strategies see the full history: the angel's strategy maps the list of the devil's removals so
  far (newest first) to its next cell; the devil's strategy maps the list of the angel's cells so
  far (newest first, ending with the origin) to its next removal. Each player's own past moves
  are determined by these, so this is the usual perfect-information game.
* `main` states the answer "yes": for some powers `0 < k < m` the angel wins. A disproof shows
  the devil wins whenever it removes more cells per turn than the angel's power.
-/

namespace OMA.S_mo_245125

/-- Cells of the 3-D board. -/
abbrev Cell := Fin 3 → ℤ

/-- An angel strategy: from the devil's removals so far (newest first), the next cell. -/
abbrev AngelStrategy := List (Finset Cell) → Cell

/-- A devil strategy: from the angel's cells so far (newest first), the next set removed. -/
abbrev DevilStrategy := List Cell → Finset Cell

/-- The history after `n` complete rounds: the angel's cells (newest first, `n + 1` of them,
the last being the origin) and the devil's removals (newest first, `n` of them). -/
def history (σ : AngelStrategy) (τ : DevilStrategy) : ℕ → List Cell × List (Finset Cell)
  | 0 => ([0], [])
  | n + 1 =>
      let h := history σ τ n
      let ds := τ h.1 :: h.2
      (σ ds :: h.1, ds)

/-- The angel's cell at the start of round `n`. -/
def pos (σ : AngelStrategy) (τ : DevilStrategy) (n : ℕ) : Cell :=
  (history σ τ n).1.headD 0

/-- The devil's move in round `n` is legal: at most `m` cells, not the angel's cell. -/
def DevilLegal (m : ℕ) (σ : AngelStrategy) (τ : DevilStrategy) (n : ℕ) : Prop :=
  (τ (history σ τ n).1).card ≤ m ∧ pos σ τ n ∉ τ (history σ τ n).1

/-- The angel's move in round `n` is legal: a different cell within king distance `k`
that is not among the cells removed so far (including this round's removal). -/
def AngelLegal (k : ℕ) (σ : AngelStrategy) (τ : DevilStrategy) (n : ℕ) : Prop :=
  pos σ τ (n + 1) ≠ pos σ τ n ∧
  (∀ i, |pos σ τ (n + 1) i - pos σ τ n i| ≤ (k : ℤ)) ∧
  ∀ d ∈ (history σ τ (n + 1)).2, pos σ τ (n + 1) ∉ d

/-- The angel of power `k` wins on `ℤ³` against a devil removing `m` cells per turn: it has a
strategy that, against every devil strategy, makes a legal move in every round in which the
devil has played legally so far. -/
def AngelWins (k m : ℕ) : Prop :=
  ∃ σ : AngelStrategy, ∀ τ : DevilStrategy, ∀ n : ℕ,
    (∀ i ≤ n, DevilLegal m σ τ i) → AngelLegal k σ τ n

/-- Sanity check: an angel of power `0` cannot move, so it loses. -/
example (m : ℕ) : ¬ AngelWins 0 m := by
  rintro ⟨σ, h⟩
  obtain ⟨hne, hk, -⟩ := h (fun _ => ∅) 0 (fun i _ => by simp [DevilLegal])
  exact hne (funext fun i => by
    have h0 := hk i
    rw [Nat.cast_zero, abs_nonpos_iff, sub_eq_zero] at h0
    exact h0)

/-- **Variants of the Angel problem (3-D, fractional power below one).** There are powers
`0 < k < m` such that the 3-D angel of power `k` wins against a devil that removes `m` cells
per turn. -/
theorem main : ∃ k m : ℕ, 0 < k ∧ k < m ∧ AngelWins k m := by
  sorry

end OMA.S_mo_245125
