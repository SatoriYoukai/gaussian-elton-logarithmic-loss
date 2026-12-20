import Elton.Weights

/-!
# Weighted paths in a finite ℓ¹ space

Both the levels and the nodes within each level carry the ℓ¹ norm.
At each level a path has one nonzero coordinate, at its ancestor.
-/

noncomputable section

namespace Elton

abbrev Tree (L : ℕ) :=
  PiLp 1 fun j : Fin (L + 1) => PiLp 1 fun _ : Fin (4 ^ j.val) => ℝ

def path (L : ℕ) (i : Fin (4 ^ L)) : Tree L :=
  WithLp.toLp 1 fun j : Fin (L + 1) =>
    PiLp.single (β := fun _ => ℝ) 1 (block j.val i) (weight L j.val)

private theorem path_level (L : ℕ) (i : Fin (4 ^ L)) (j : Fin (L + 1)) :
    path L i j = PiLp.single 1 (block j.val i) (weight L j.val) := rfl

private theorem path_level_norm (L : ℕ) (i : Fin (4 ^ L)) (j : Fin (L + 1)) :
    ‖path L i j‖ = weight L j.val := by
  rw [path_level, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _)]

theorem path_unit (L : ℕ) (i : Fin (4 ^ L)) : ‖path L i‖ = 1 := by
  rw [PiLp.norm_eq_of_L1, ← weight_sum L]
  exact Finset.sum_congr rfl fun j _ => path_level_norm L i j

private theorem path_sum_coord (L : ℕ) (a : Fin (4 ^ L) → ℝ)
    (j : Fin (L + 1)) (b : Fin (4 ^ j.val)) :
    (∑ i, a i • path L i) j b = weight L j.val * ∑ i ∈ fiber L j.val b, a i := by
  rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    fiber, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change a i * path L i j b = _
  rw [path_level, PiLp.single_apply]
  by_cases h : block j.val i = b
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

/-- Summing coefficients at a node gives the signed mass of its descendants. -/
theorem path_sum_norm (L : ℕ) : PathNorm (path L) := by
  intro a
  rw [PiLp.norm_eq_of_L1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.norm_eq_of_L1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [path_sum_coord, Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg _ _)]

/-- The common initial levels cancel, and each path contributes at most its tail. -/
theorem path_dist (L : ℕ) : ClosePaths (path L) := by
  intro q hq i k hagree
  rw [PiLp.norm_eq_of_L1, ← weight_tail L q hq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [PiLp.sub_apply]
  by_cases h : j.val < q
  · simp [h, path_level, hagree j.val h]
  · rw [if_neg h, two_mul]
    exact (norm_sub_le (path L i j) (path L k j)).trans_eq
      (congrArg₂ (· + ·) (path_level_norm L i j) (path_level_norm L k j))

end Elton
