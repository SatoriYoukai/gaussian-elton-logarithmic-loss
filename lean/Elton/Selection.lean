import Elton.Basic

/-!
# Upper bound on every selection

The first level with enough nodes to index the selected set controls both
its size and the distance between some two of its paths.
-/

namespace Elton

variable {L : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Test the lower estimate on a difference of two coordinate vectors. -/
private theorem pair_lower_bound {x : Fin (4 ^ L) → X} {J : Finset (Fin (4 ^ L))}
    {t : ℝ} (hlo : ∀ a : Fin (4 ^ L) → ℝ,
      t * ∑ i ∈ J, |a i| ≤ ‖∑ i ∈ J, a i • x i‖)
    {i k : Fin (4 ^ L)} (hi : i ∈ J) (hk : k ∈ J) (hik : i ≠ k) :
    t * 2 ≤ ‖x i - x k‖ := by
  let a : Fin (4 ^ L) → ℝ :=
    fun z => (if i = z then 1 else 0) - (if k = z then 1 else 0)
  have habs (z) : |a z| =
      (if i = z then (1 : ℝ) else 0) + (if k = z then 1 else 0) := by
    by_cases hz : i = z
    · subst z
      simp [a, hik.symm]
    · by_cases hz' : k = z <;> simp [a, hz, hz']
  have hmass : ∑ z ∈ J, |a z| = 2 := by
    simp only [habs, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hi, if_pos hk,
      one_add_one_eq_two]
  have hsum : ∑ z ∈ J, a z • x z = x i - x k := by
    simp only [a, sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, if_pos hi, if_pos hk]
  simpa only [hmass, hsum] using hlo a

/-- Distinct leaves meeting at level `p` agree at every level through `p`. -/
private theorem colliding_paths (J : Finset (Fin (4 ^ L))) {p : ℕ}
    (hp : 4 ^ p < J.card) :
    ∃ i ∈ J, ∃ k ∈ J, i ≠ k ∧ ∀ j : ℕ, j < p + 1 → block j i = block j k := by
  have hlt : (Finset.univ : Finset (Fin (4 ^ p))).card < J.card := by
    simpa using hp
  obtain ⟨i, hi, k, hk, hik, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := block (L := L) p) hlt
      (fun _ _ => Finset.mem_univ _)
  refine ⟨i, hi, k, hk, hik, ?_⟩
  intro j hj
  have hd : 4 ^ j ∣ (4 ^ p : ℕ) := pow_dvd_pow 4 (Nat.le_of_lt_succ hj)
  have he : i.val % 4 ^ p = k.val % 4 ^ p := congrArg Fin.val heq
  apply Fin.ext
  change i.val % 4 ^ j = k.val % 4 ^ j
  rw [← Nat.mod_mod_of_dvd i.val hd, ← Nat.mod_mod_of_dvd k.val hd, he]

/-- Uniform estimate for every admissible subset and all selection parameters. -/
theorem selection_bound {x : Fin (4 ^ L) → X} (hx : ClosePaths x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ht1 : t ≤ 1)
    {J : Finset (Fin (4 ^ L))} (hJ : s * (↑(4 ^ L : ℕ) : ℝ) ≤ (J.card : ℝ))
    (hlo : ∀ a : Fin (4 ^ L) → ℝ, t * ∑ i ∈ J, |a i| ≤ ‖∑ i ∈ J, a i • x i‖) :
    t * Real.sqrt s * (2 : ℝ) ^ L ≤ 1 := by
  have hfull : J.card ≤ 4 ^ L := by simpa using J.card_le_univ
  have hex : ∃ q : ℕ, J.card ≤ 4 ^ q := ⟨L, hfull⟩
  obtain ⟨q, hqL, hcard, hmin⟩ :
      ∃ q : ℕ, q ≤ L ∧ J.card ≤ 4 ^ q ∧ ∀ p < q, 4 ^ p < J.card :=
    ⟨Nat.find hex, Nat.find_min' hex hfull, Nat.find_spec hex,
      fun _ hp => lt_of_not_ge (Nat.find_min hex hp)⟩
  have hscale : t ≤ ((2 : ℝ) ^ q)⁻¹ := by
    cases q with
    | zero => simpa using ht1
    | succ p =>
      obtain ⟨i, hi, k, hk, hik, he⟩ := colliding_paths J (hmin p (Nat.lt_succ_self p))
      have hpair := (pair_lower_bound hlo hi hk hik).trans (hx (p + 1) hqL i k he)
      linarith only [hpair]
  have hsq (r : ℕ) : ((2 : ℝ) ^ r) ^ 2 = (↑(4 ^ r : ℕ) : ℝ) := by
    rw [← pow_mul, Nat.mul_comm r 2, pow_mul]
    norm_num
  have hsize : Real.sqrt s * (2 : ℝ) ^ L ≤ (2 : ℝ) ^ q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hs.le, hsq L, hsq q]
    exact hJ.trans (by exact_mod_cast hcard)
  calc
    _ = t * (Real.sqrt s * (2 : ℝ) ^ L) := mul_assoc _ _ _
    _ ≤ t * (2 : ℝ) ^ q := mul_le_mul_of_nonneg_left hsize ht.le
    _ ≤ ((2 : ℝ) ^ q)⁻¹ * (2 : ℝ) ^ q :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

end Elton
