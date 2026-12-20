import Mathlib

/-! Absolute first moments of sums of independent standard real Gaussian variables. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Elton

/-- Absolute first moment of the standard real Gaussian law. -/
noncomputable def moment : ℝ := ∫ x : ℝ, |x| ∂(gaussianReal 0 1)

private theorem integrable_abs_gaussian (v : ℝ≥0) :
    Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) := by
  have h : Integrable id (gaussianReal 0 v) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 (by simp))
  exact h.abs

theorem moment_pos : 0 < moment := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hs : Function.support (fun x : ℝ => |x|) = ({0} : Set ℝ)ᶜ := by
    ext x
    simp [Function.mem_support]
  unfold moment
  rw [integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) (integrable_abs_gaussian 1),
    hs, measure_compl (measurableSet_singleton _) (measure_ne_top _ _)]
  simp

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {g : Fin n → Ω → ℝ}

private theorem block_law (hi : iIndepFun g μ)
    (hl : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (S : Finset (Fin n)) :
    HasLaw (∑ i ∈ S, g i) (gaussianReal 0 S.card) μ := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (Filter.EventuallyEq.rfl)
  | @insert i S hiS ih =>
    have hind := hi.indepFun_finsetSum_of_notMem₀ (fun j => (hl j).aemeasurable) hiS
    have h := hind.hasLaw_add ih (hl i)
    rw [gaussianReal_conv_gaussianReal, zero_add] at h
    rw [Finset.sum_insert hiS, add_comm (g i), Finset.card_insert_of_notMem hiS, Nat.cast_succ]
    exact h

private theorem scaled_law (k : ℕ) :
    HasLaw (fun x : ℝ => Real.sqrt (k : ℝ) * x) (gaussianReal 0 k) (gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  apply congrArg (gaussianReal 0)
  apply NNReal.eq
  rw [NNReal.coe_mk, NNReal.coe_natCast, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The absolute first moment scales as the square root of the block size,
including for the empty block. -/
theorem gauss_block (hi : iIndepFun g μ)
    (hl : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (S : Finset (Fin n)) :
    Integrable (fun ω => |∑ i ∈ S, g i ω|) μ ∧
      (∫ ω, |∑ i ∈ S, g i ω| ∂μ) = Real.sqrt (S.card : ℝ) * moment := by
  have h : HasLaw (fun ω => ∑ i ∈ S, g i ω) (gaussianReal 0 S.card) μ := by
    have hs : (fun ω => ∑ i ∈ S, g i ω) = ∑ i ∈ S, g i := by
      funext ω
      rw [Finset.sum_apply]
    rw [hs]
    exact block_law hi hl S
  have ha := integrable_abs_gaussian S.card
  constructor
  · rw [← h.map_eq] at ha
    exact ha.comp_aemeasurable h.aemeasurable
  · calc
      _ = ∫ x : ℝ, |x| ∂(gaussianReal 0 S.card) :=
        h.integral_comp ha.aestronglyMeasurable
      _ = ∫ x : ℝ, |Real.sqrt (S.card : ℝ) * x| ∂(gaussianReal 0 1) :=
        ((scaled_law S.card).integral_comp ha.aestronglyMeasurable).symm
      _ = _ := by
        simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), integral_const_mul, moment]

/-- A probability space supporting the required family, for each dimension. -/
theorem gauss_exists (n : ℕ) :
    ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (g : Fin n → Ω → ℝ), iIndepFun g μ ∧ ∀ i, HasLaw (g i) (gaussianReal 0 1) μ := by
  obtain ⟨Ω, m, μ, g, _, hl, hi, hμ⟩ := exists_iid (Fin n) (gaussianReal 0 1)
  exact ⟨Ω, m, μ, hμ, g, hi, hl⟩

end Elton
