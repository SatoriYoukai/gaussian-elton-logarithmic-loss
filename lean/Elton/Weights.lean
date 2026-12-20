import Elton.Basic

/-! # Weights and tails of paths -/

noncomputable section

namespace Elton

/-- The total weight on levels `q` through `L`. -/
theorem weight_tail (L q : ℕ) (hq : q ≤ L) :
    (∑ j : Fin (L + 1), if j.val < q then 0 else weight L j.val) =
      ((2 : ℝ) ^ q)⁻¹ := by
  let f (j : ℕ) := if j ≤ L then ((2 : ℝ) ^ (max q j))⁻¹ else 0
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < q then 0 else weight L j)]
  calc
    _ = ∑ j ∈ Finset.range (L + 1), (f j - f (j+1)) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hjL := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      by_cases h : j < q
      · simp [h, f, hjL, show j + 1 ≤ L by omega,
          max_eq_left h.le]
      have hqj : q ≤ j := Nat.le_of_not_lt h
      by_cases he : j = L
      · subst j
        simp [h, f, max_eq_right hq, weight]
      simp only [if_neg h, weight, if_neg he, f, if_pos hjL, if_pos (show j + 1 ≤ L by omega),
        max_eq_right hqj, max_eq_right (show q ≤ j + 1 by omega)]
      rw [pow_succ, mul_inv_rev]
      ring
    _ = f 0 - f (L+1) := Finset.sum_range_sub' f _
    _ = _ := by simp [f]

theorem weight_sum (L : ℕ) :
    (∑ j : Fin (L + 1), weight L j.val) = 1 := by
  simpa using weight_tail L 0 (Nat.zero_le _)

/-- Each nonterminal level contributes one half after scaling by the
square root of its number of nodes. The last level contributes one. -/
theorem weighted_sum (L : ℕ) :
    (∑ j : Fin (L + 1), weight L j.val * (2 : ℝ) ^ j.val) = 1 + (L : ℝ) / 2 := by
  rw [Fin.sum_univ_castSucc]
  have h (j : Fin L) : weight L j.castSucc.val * (2 : ℝ) ^ j.castSucc.val = 1 / 2 := by
    simp only [Fin.val_castSucc, weight, if_neg j.isLt.ne, pow_succ]
    field_simp
  simp_rw [h]
  simp [weight]
  ring

end Elton
