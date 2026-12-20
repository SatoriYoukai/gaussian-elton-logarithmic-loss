import Elton.Weights

/-!
# Expected path norm

Fixing the low base-four digits leaves the remaining digits free. The resulting
equal fiber sizes reduce the expected norm to the weighted sum over levels.
-/

noncomputable section

open MeasureTheory

namespace Elton

private theorem card_residue {N m n : ℕ} (h : N = m * n) (b : Fin n) :
    (Finset.univ.filter fun i : Fin N => i.val % n = b.val).card = m := by
  subst N
  calc
    _ = (Finset.univ : Finset (Fin m)).card := by
      symm
      refine Finset.card_bij (fun a _ => finProdFinEquiv (a, b)) ?_ ?_ ?_
      · intro a _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt b.isLt)⟩
      · intro a _ a' _ ha
        exact congrArg Prod.fst (finProdFinEquiv.injective ha)
      · intro i hi
        have hi' : (finProdFinEquiv.symm i).2 = b :=
          Fin.ext (Finset.mem_filter.mp hi).2
        refine ⟨(finProdFinEquiv.symm i).1, Finset.mem_univ _, ?_⟩
        rw [← hi']
        exact finProdFinEquiv.apply_symm_apply i
    _ = m := by rw [Finset.card_univ, Fintype.card_fin]

/-- Each level-`j` node has precisely `4 ^ (L - j)` leaves. -/
theorem card_fiber {L j : ℕ} (hj : j ≤ L) (b : Fin (4 ^ j)) :
    (fiber L j b).card = 4 ^ (L - j) := by
  have heq : fiber L j b =
      Finset.univ.filter (fun i : Fin (4 ^ L) => i.val % 4 ^ j = b.val) := by
    ext i
    simp [fiber, block, Fin.ext_iff]
  rw [heq]
  exact card_residue (by rw [← pow_add, Nat.sub_add_cancel hj]) b

private theorem four_pow_square (j : ℕ) : (4 : ℝ) ^ j = (2 ^ j : ℝ) ^ 2 := by
  rw [pow_right_comm (2 : ℝ) j 2, show (2 : ℝ) ^ 2 = 4 by norm_num]

/-- Any family with the stated absolute block moments gives this expectation.
No independence between levels or between nodes is needed for summation. -/
theorem path_expectation {L : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : Fin (4 ^ L) → X} (hx : PathNorm x) {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Fin (4 ^ L) → Ω → ℝ} {M : ℝ}
    (hb : ∀ S : Finset (Fin (4 ^ L)), Integrable (fun ω => |∑ i ∈ S, g i ω|) μ ∧
      (∫ ω, |∑ i ∈ S, g i ω| ∂μ) = Real.sqrt (S.card : ℝ) * M) :
    (∫ ω, ‖∑ i, g i ω • x i‖ ∂μ) = M * (1 + (L : ℝ) / 2) * (2 : ℝ) ^ L := by
  let B (j : ℕ) (b : Fin (4 ^ j)) (ω : Ω) := |∑ i ∈ fiber L j b, g i ω|
  have hB (j : ℕ) (b : Fin (4 ^ j)) : Integrable (B j b) μ :=
    (hb (fiber L j b)).1
  have hlevel (j : ℕ) (hj : j ≤ L) :
      (∫ ω, ∑ b : Fin (4 ^ j), B j b ω ∂μ) = (2 : ℝ) ^ j * (2 ^ L * M) := by
    have hterm (b : Fin (4 ^ j)) : (∫ ω, B j b ω ∂μ) = (2 : ℝ) ^ (L - j) * M := by
      dsimp only [B]
      rw [(hb (fiber L j b)).2, card_fiber hj, Nat.cast_pow, Nat.cast_ofNat,
        four_pow_square, Real.sqrt_sq (by positivity)]
    rw [integral_finsetSum Finset.univ (f := B j) (fun b _ => hB j b)]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, four_pow_square]
    have hp : (2 : ℝ) ^ j * 2 ^ (L - j) = 2 ^ L := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    rw [← hp]
    ring
  let A (j : Fin (L + 1)) (ω : Ω) := weight L j.val * ∑ b : Fin (4 ^ j.val), B j.val b ω
  have hA (j : Fin (L + 1)) : Integrable (A j) μ :=
    (integrable_finsetSum Finset.univ (f := B j.val) (fun b _ => hB j.val b)).const_mul
      (weight L j.val)
  calc
    _ = ∫ ω, ∑ j : Fin (L + 1), A j ω ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => hx (fun i => g i ω)
    _ = ∑ j : Fin (L + 1), ∫ ω, A j ω ∂μ :=
      integral_finsetSum Finset.univ (f := A) (fun j _ => hA j)
    _ = (∑ j : Fin (L + 1), weight L j.val * (2 : ℝ) ^ j.val) * (2 ^ L * M) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro j _
      dsimp only [A]
      rw [integral_const_mul, hlevel j.val (Nat.le_of_lt_succ j.isLt), mul_assoc]
    _ = _ := by rw [weighted_sum]; ring

end Elton
