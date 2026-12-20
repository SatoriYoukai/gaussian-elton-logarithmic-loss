import Mathlib

/-!
# The four-way tree

A leaf is its index in base four, starting at the least significant digit.
The level-zero node is the root. All remaining weight goes on the last level.
-/

noncomputable section

namespace Elton

def block {L : ℕ} (j : ℕ) (i : Fin (4 ^ L)) : Fin (4 ^ j) :=
  ⟨i.val % 4 ^ j, Nat.mod_lt _ (by positivity)⟩

def fiber (L j : ℕ) (b : Fin (4 ^ j)) : Finset (Fin (4 ^ L)) :=
  Finset.univ.filter fun i => block j i = b

def weight (L j : ℕ) : ℝ :=
  if j = L then ((2 : ℝ) ^ L)⁻¹ else ((2 : ℝ) ^ (j + 1))⁻¹

theorem weight_nonneg (L j : ℕ) : 0 ≤ weight L j := by
  unfold weight
  split <;> positivity

/-- The distance bound supplied by agreement before level `q`. -/
def ClosePaths {L : ℕ} {X : Type} [NormedAddCommGroup X]
    (x : Fin (4 ^ L) → X) : Prop :=
  ∀ (q : ℕ), q ≤ L → ∀ i k, (∀ j : ℕ, j < q → block j i = block j k) →
    ‖x i - x k‖ ≤ 2 * ((2 : ℝ) ^ q)⁻¹

/-- The norm of an arbitrary linear combination, grouped by node. -/
def PathNorm {L : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : Fin (4 ^ L) → X) : Prop :=
  ∀ a : Fin (4 ^ L) → ℝ, ‖∑ i, a i • x i‖ =
    ∑ j : Fin (L + 1), weight L j.val *
      ∑ b : Fin (4 ^ j.val), |∑ i ∈ fiber L j.val b, a i|

end Elton
