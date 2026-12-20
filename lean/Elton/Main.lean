import Elton.Expectation
import Elton.Gaussian
import Elton.Selection
import Elton.Tree

/-!
# Negative answer to Naor's Question 104

We read the upper limit of the Gaussian sum as `n`, the number of unit vectors.
The product must be attained by the very same triple that satisfies the
cardinality and lower norm bounds.
-/

open MeasureTheory ProbabilityTheory

namespace Elton

/-- The conclusion requested in Question 104 for fixed data. -/
def Selection {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c δ : ℝ) (x : Fin n → X) : Prop :=
  ∃ (s t : ℝ) (J : Finset (Fin n)), 0 < s ∧ s ≤ 1 ∧ 0 < t ∧ t ≤ 1 ∧
    c * δ ≤ t * Real.sqrt s ∧ s * (n : ℝ) ≤ (J.card : ℝ) ∧
    ∀ a : Fin n → ℝ, t * ∑ i ∈ J, |a i| ≤ ‖∑ i ∈ J, a i • x i‖

/-- The expected norm for any realization of the independent standard Gaussians. -/
theorem gaussian_path_norm (L : ℕ) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Fin (4 ^ L) → Ω → ℝ} (hi : iIndepFun g μ)
    (hl : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) :
    (∫ ω, ‖∑ i, g i ω • path L i‖ ∂μ) =
      moment * (1 + (L : ℝ) / 2) * (2 : ℝ) ^ L :=
  path_expectation (path_sum_norm L) (gauss_block hi hl)

/-- Choose a depth large enough that `δ = (2/c)/2^L` lies in the open
unit interval and the expected norm reaches at least `δ n`. -/
private theorem choose_depth (c : ℝ) (hc : 0 < c) :
    ∃ (L : ℕ) (δ : ℝ), 0 < δ ∧ δ < 1 ∧
      δ * (↑(4 ^ L : ℕ) : ℝ) ≤ moment * (1 + (L : ℝ) / 2) * (2 : ℝ) ^ L ∧
      1 < c * δ * (2 : ℝ) ^ L := by
  have hm := moment_pos
  obtain ⟨L, hL⟩ := exists_nat_gt (max (2 / c) (2 * (2 / c) / moment))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hL
  have hpow : (L : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast L.lt_two_pow_self
  have hpos : 0 < (2 : ℝ) ^ L := by positivity
  have hsize : (↑(4 ^ L : ℕ) : ℝ) = ((2 : ℝ) ^ L) ^ 2 := by
    rw [pow_right_comm (2 : ℝ) L 2]
    norm_num
  refine ⟨L, 2 / c / 2 ^ L, by positivity, (div_lt_one hpos).mpr (h₁.trans hpow), ?_, ?_⟩
  · rw [hsize, sq, ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
    apply mul_le_mul_of_nonneg_right _ hpos.le
    linarith only [hm, (div_lt_iff₀ hm).mp h₂]
  · rw [mul_assoc, div_mul_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hc.ne']
    norm_num

/-- For every proposed constant there are actual probability and Banach spaces,
standard independent Gaussians and unit vectors for which every selection fails. -/
theorem counterexample (c : ℝ) (hc : 0 < c) :
    ∃ n : ℕ, 0 < n ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ (X : Type) (_a : NormedAddCommGroup X) (_v : NormedSpace ℝ X)
        (_ : CompleteSpace X) (x : Fin n → X) (Ω : Type) (_m : MeasurableSpace Ω)
        (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (g : Fin n → Ω → ℝ),
        (∀ i, ‖x i‖ = 1) ∧ iIndepFun g μ ∧ (∀ i, HasLaw (g i) (gaussianReal 0 1) μ) ∧
        δ * (n : ℝ) ≤ (∫ ω, ‖∑ i, g i ω • x i‖ ∂μ) ∧ ¬ Selection c δ x := by
  obtain ⟨L, δ, hδ, hδ1, hE, hgap⟩ := choose_depth c hc
  obtain ⟨Ω, m, μ, hμ, g, hi, hl⟩ := gauss_exists (4 ^ L)
  refine ⟨4 ^ L, by positivity, δ, hδ, hδ1, Tree L, inferInstance, inferInstance,
    inferInstance, path L, Ω, m, μ, hμ, g, path_unit L, hi, hl, ?_, ?_⟩
  · rw [gaussian_path_norm L hi hl]
    exact hE
  · rintro ⟨s, t, J, hs, -, ht, ht1, hprod, hJ, hlo⟩
    have hub := selection_bound (path_dist L) hs ht ht1 hJ hlo
    exact hgap.not_ge ((mul_le_mul_of_nonneg_right hprod (by positivity)).trans hub)

/-- No uniform positive constant satisfies the implication in Question 104. -/
theorem no_universal_constant :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ → δ < 1 →
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        (x : Fin n → X), (∀ i, ‖x i‖ = 1) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (g : Fin n → Ω → ℝ), iIndepFun g μ →
      (∀ i, HasLaw (g i) (gaussianReal 0 1) μ) →
      δ * (n : ℝ) ≤ (∫ ω, ‖∑ i, g i ω • x i‖ ∂μ) → Selection c δ x := by
  rintro ⟨c, hc, h⟩
  obtain ⟨n, hn, δ, hδ, hδ1, X, a, v, d, x, Ω, m, μ, hμ, g, hx, hi, hl, hE, hno⟩ :=
    counterexample c hc
  exact hno (h n hn δ hδ hδ1 X x hx Ω μ g hi hl hE)

end Elton
