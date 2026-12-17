import Mathlib

/-!
# Compass and straightedge construction of Poncelet polygons

Source: https://mathoverflow.net/questions/386051
Credit: @jdenwood

A Poncelet (bicentric) polygon is a polygon that is inscribed in one circle and circumscribed about
another: all vertices lie on the first circle and all sides are tangent to the second. Every regular
polygon is one. The source asks for which `n` a NON-regular Poncelet `n`-gon can be constructed
with compass and straightedge. The asker knows constructions for `n = 2^k`, `3 * 2^k` and
`5 * 2^k`, and does not know whether there is one for `n = 15`. The question has no answer (only
comments about the pentagon case).

Formalized here: the open case the asker singles out, `n = 15`, as an existence statement: there
is a non-regular bicentric 15-gon all of whose vertices are constructible. A disproof shows that
no such 15-gon exists.

Conventions:
* Points are complex numbers. `Constructible` is the least set of complex numbers containing `0`
  and `1` and closed under `+`, negation, `*`, inverses and square roots. This is the standard
  algebraic description of the points constructible with compass and straightedge from the two
  points `0` and `1` (a construction of a polygon may start from two given points, which we put at
  `0` and `1`). The inverse of `0` is `0` in Lean, which adds nothing.
* A polygon is `v : Fin n → ℂ` with `n ≥ 3` distinct vertices taken in the cyclic order
  `v 0, v 1, …, v (n-1), v 0` (`finRotate n i` is the vertex after `v i`). It is required to be
  strictly convex and counterclockwise: every other vertex lies strictly to the left of the
  directed side from `v i` to the next vertex. So the sides do not cross and the polygon is
  traversed once; a star polygon is excluded. Reversing the order of the vertices handles the
  clockwise case, so this loses nothing.
* Inscribed: all vertices are at the same distance from a point `c`.
* Circumscribed: there is a circle with center `c'` and radius `r > 0` such that each side line
  stays at distance at least `r` from `c'` and the side segment contains a point at distance
  exactly `r` from `c'`; that is, each side is tangent to the circle at a point of the side.
  For a strictly convex polygon this forces the circle to lie inside the polygon.
* Non-regular: not all sides have the same length. For a polygon inscribed in a circle, equal sides
  mean equal central angles, so this is exactly "not regular".
-/

namespace OMA.S_mo_386051

/-- Complex numbers constructible with compass and straightedge from `0` and `1`: the least set
containing `0`, `1` and closed under the field operations and square roots. -/
inductive Constructible : ℂ → Prop
  | zero : Constructible 0
  | one : Constructible 1
  | add {a b : ℂ} : Constructible a → Constructible b → Constructible (a + b)
  | neg {a : ℂ} : Constructible a → Constructible (-a)
  | mul {a b : ℂ} : Constructible a → Constructible b → Constructible (a * b)
  | inv {a : ℂ} : Constructible a → Constructible a⁻¹
  | sqrt {a w : ℂ} : Constructible a → w ^ 2 = a → Constructible w

/-- `b` lies strictly to the left of the directed line from `p` to `q`
(the cross product of `q - p` and `b - p` is positive). -/
def StrictlyLeft (p q b : ℂ) : Prop :=
  0 < ((starRingEnd ℂ) (q - p) * (b - p)).im

/-- The side from `p` to `q` is tangent to the circle with center `c` and radius `r` at a point of
the side: the whole line through `p` and `q` stays at distance at least `r` from `c`, and some
point of the segment is at distance exactly `r`. -/
def SideTangent (p q c : ℂ) (r : ℝ) : Prop :=
  (∀ s : ℝ, r ≤ dist (p + (s : ℂ) * (q - p)) c) ∧
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ dist (p + (t : ℂ) * (q - p)) c = r

/-- `v` is a bicentric (Poncelet) `n`-gon: `n ≥ 3` distinct vertices forming a strictly convex
counterclockwise polygon, inscribed in a circle and with every side tangent to a second circle. -/
def IsBicentric {n : ℕ} (v : Fin n → ℂ) : Prop :=
  3 ≤ n ∧ Function.Injective v ∧
    (∀ i j : Fin n, j ≠ i → j ≠ finRotate n i → StrictlyLeft (v i) (v (finRotate n i)) (v j)) ∧
    (∃ (c : ℂ) (R : ℝ), ∀ i, dist (v i) c = R) ∧
    (∃ (c : ℂ) (r : ℝ), 0 < r ∧ ∀ i, SideTangent (v i) (v (finRotate n i)) c r)

/-- The polygon `v` has all sides of the same length (for an inscribed polygon: it is regular). -/
def EqualSides {n : ℕ} (v : Fin n → ℂ) : Prop :=
  ∀ i j : Fin n, dist (v i) (v (finRotate n i)) = dist (v j) (v (finRotate n j))

/-- The case `n = 15` of the question: there is a non-regular Poncelet 15-gon constructible with
compass and straightedge. -/
theorem main :
    ∃ v : Fin 15 → ℂ, IsBicentric v ∧ ¬ EqualSides v ∧ ∀ i, Constructible (v i) := by
  sorry

end OMA.S_mo_386051
