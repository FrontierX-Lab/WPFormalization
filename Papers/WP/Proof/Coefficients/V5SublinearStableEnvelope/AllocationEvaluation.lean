import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.CompleteEnvelope
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.ActualFactors

/-! Appendix S, Step 4 on the original allocation. Moving only the exterior
stable vertices to the second saddle radius costs a power of their total
topological complexity. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace WP.V5.Stage1.SublinearEnvelope

open Set Finset WP.Analysis WP.V5.Stage1.StableEnvelope WP.V5.Stage1.GraphCoefficient
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ComplementaryAllocation

private lemma compact_ratio_le {C a b : ℝ} (hC : 0 < C)
    (ha : a ≤ C) (hb : C⁻¹ ≤ b) : a / b ≤ C ^ 2 := by
  have hb0 := (inv_pos.mpr hC).trans_le hb
  refine (div_le_iff₀ hb0).mpr (ha.trans ?_)
  calc
    C = C ^ 2 * C⁻¹ := by field_simp [hC.ne']
    _ ≤ C ^ 2 * b := mul_le_mul_of_nonneg_left hb (sq_nonneg _)

private lemma scalePower_pos (g p : ℕ) (x : ℝ)
    (hS : 0 < sourceAction x) (hR : 0 < sourceRho x) : 0 < scalePower g p x := by
  unfold scalePower
  exact mul_pos (mul_pos (by positivity) (pow_pos (inv_pos.mpr hS) _))
    (Real.rpow_pos_of_pos hR _)

private lemma scalePower_moved_le (g p : ℕ) (hs : Stable g p)
    (C x y : ℝ) (hC : 1 ≤ C)
    (hxS : C⁻¹ ≤ sourceAction x ∧ sourceAction x ≤ C)
    (hyS : C⁻¹ ≤ sourceAction y ∧ sourceAction y ≤ C)
    (hxR : C⁻¹ ≤ sourceRho x ∧ sourceRho x ≤ C)
    (hyR : C⁻¹ ≤ sourceRho y ∧ sourceRho y ≤ C) :
    scalePower g p y ≤ C ^ (5 * complexity g p) * scalePower g p x := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hxS0 := (inv_pos.mpr hC0).trans_le hxS.1
  have hyS0 := (inv_pos.mpr hC0).trans_le hyS.1
  have hxR0 := (inv_pos.mpr hC0).trans_le hxR.1
  have hyR0 := (inv_pos.mpr hC0).trans_le hyR.1
  have hpow : p ≤ 3 * complexity g p := by unfold complexity Stable at *; omega
  have haction : (sourceAction y)⁻¹ ^ complexity g p /
      (sourceAction x)⁻¹ ^ complexity g p ≤ C ^ (2 * complexity g p) := by
    rw [← div_pow, inv_div_inv, pow_mul]
    exact pow_le_pow_left₀ (div_nonneg hxS0.le hyS0.le)
      (compact_ratio_le hC0 hxS.2 hyS.1) _
  have hrho : Real.rpow (sourceRho y) ((p : ℝ) / 2) /
      Real.rpow (sourceRho x) ((p : ℝ) / 2) ≤ C ^ (3 * complexity g p) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.div_rpow hyR0.le hxR0.le]
    calc
      _ ≤ Real.rpow (C ^ 2) ((p : ℝ) / 2) :=
        Real.rpow_le_rpow (div_nonneg hyR0.le hxR0.le)
          (compact_ratio_le hC0 hyR.2 hxR.1) (by positivity)
      _ = C ^ p := by
        simp only [Real.rpow_eq_pow]
        rw [show C ^ (2 : ℕ) = C ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul hC0.le, show (2 : ℝ) * ((p : ℝ) / 2) = (p : ℝ) by ring,
          Real.rpow_natCast]
      _ ≤ C ^ (3 * complexity g p) := pow_le_pow_right₀ hC hpow
  have hpos := scalePower_pos g p x hxS0 hxR0
  apply (div_le_iff₀ hpos).mp
  simp only [scalePower]
  rw [mul_div_mul_comm, mul_div_mul_left _ _ (by positivity : (4 : ℝ)⁻¹ ^ g ≠ 0), show 5 * complexity g p = 2 * complexity g p + 3 * complexity g p by omega,
    pow_add]
  exact mul_le_mul haction hrho
    (div_nonneg (Real.rpow_nonneg hyR0.le _) (Real.rpow_nonneg hxR0.le _)) (by positivity)

private lemma outside_complexity_sum (D : ComplementaryAllocation) :
    (∑ i ∈ D.stableVertices.erase D.root, complexity (D.genus i) (D.degree i)) =
      D.outsideTopology.toNat + (D.stableVertices.card - 1) := by
  have hroot : D.root ∈ D.stableVertices := mem_filter.mpr
    ⟨mem_univ _, D.root_stable_before_cusps⟩
  have hcast :
      (∑ i ∈ D.stableVertices.erase D.root, (complexity (D.genus i) (D.degree i) : ℤ)) =
        D.outsideTopology + (D.stableVertices.erase D.root).card := by
    unfold outsideTopology
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sub_add_cancel]
    apply sum_congr rfl
    intro i hi
    have h := (mem_filter.mp (mem_of_mem_erase hi)).2
    unfold complexity topologicalIndex at *
    omega
  rw [card_erase_of_mem hroot] at hcast
  exact_mod_cast (show
    ((∑ i ∈ D.stableVertices.erase D.root, complexity (D.genus i) (D.degree i) : ℕ) : ℤ) =
      ((D.outsideTopology.toNat + (D.stableVertices.card - 1) : ℕ) : ℤ) by
    rw [Nat.cast_sum, hcast, Nat.cast_add, Int.toNat_of_nonneg D.deficit_split.2.2.2.2.1])

private lemma gammaWeight_factorial {h : ℕ} (hh : 1 ≤ h) :
    WP.TightSeparating.gammaWeight h = ((h - 1).factorial : ℝ) / Real.sqrt (h : ℝ) := by
  unfold WP.TightSeparating.gammaWeight
  have he : (h : ℝ) = ((h - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show h = h - 1 + 1 by omega)
  nth_rw 1 [he]
  rw [Real.Gamma_nat_eq_factorial]

private lemma allocation_gamma_quotient (D : ComplementaryAllocation)
    (hlarge : D.carrierComplexity.toNat + 2 ≤ D.g) :
    (∏ i ∈ D.stableVertices, WP.TightSeparating.gammaWeight (complexity (D.genus i) (D.degree i))) /
      WP.TightSeparating.gammaWeight (complexity D.g 1) ≤
      2 * Real.sqrt (D.stableVertices.card : ℝ) *
        ((∏ i ∈ D.stableVertices, ((complexity (D.genus i) (D.degree i) - 1).factorial : ℝ)) /
          ((2 * D.g - 2).factorial : ℝ)) := by
  have hg : 1 ≤ D.g := by omega
  have hp : 1 ≤ complexity D.g 1 := by unfold complexity; omega
  have hH : (complexity D.g 1 : ℝ) = 2 * (D.g : ℝ) - 1 := by
    have h : (complexity D.g 1 : ℤ) = 2 * (D.g : ℤ) - 1 := by unfold complexity; omega
    exact_mod_cast h
  have hfac : complexity D.g 1 - 1 = 2 * D.g - 2 := by unfold complexity; omega
  have hgamma :
      (∏ i ∈ D.stableVertices, WP.TightSeparating.gammaWeight (complexity (D.genus i) (D.degree i))) =
        (∏ i ∈ D.stableVertices,
          ((complexity (D.genus i) (D.degree i) - 1).factorial : ℝ) /
            Real.sqrt (complexity (D.genus i) (D.degree i) : ℝ)) := by
    apply prod_congr rfl
    intro i hi
    exact gammaWeight_factorial ((allocation_scalar_budgets D).2.2.2.2.2.2.2.2 i hi).2
  rw [hgamma, gammaWeight_factorial hp, hfac, hH, prod_div_distrib, div_div_div_comm, div_eq_mul_inv, inv_div]
  rw [mul_comm (2 * Real.sqrt (D.stableVertices.card : ℝ))]
  exact mul_le_mul_of_nonneg_left (allocation_sqrt_product_bound D hlarge)
    (div_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity))

/-- For one actual genus allocation, the stable factors divided by the same
parent generating function retain the paper's factorial quotient. At equal
radii the additional cost is zero. Moving just the exterior stable factors
costs an exponential in the actual exterior complexity (j+w-1). -/
theorem allocation_stable_evaluation_bound (P : PsiTheory) (a : ℝ)
    (ha : a ∈ Ico 0 xCritical) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ (D : ComplementaryAllocation)
      (_hlarge : D.carrierComplexity.toNat + 2 ≤ D.g) (x y : ℝ),
      x ∈ Icc 0 a → y ∈ Icc 0 a → 0 < x → 0 < y →
      (∏ i ∈ D.stableVertices, markedF P (D.genus i) (D.degree i) (if i = D.root then x else y)) /
        markedF P D.g 1 x ≤
        C ^ (3 * (D.carrierComplexity.toNat + D.blocks) + D.stableVertices.card + 2 +
          (if y = x then 0 else 5 * (D.outsideTopology.toNat + (D.stableVertices.card - 1)))) *
        Real.sqrt (D.stableVertices.card : ℝ) *
        ((∏ i ∈ D.stableVertices, ((complexity (D.genus i) (D.degree i) - 1).factorial : ℝ)) /
          ((2 * D.g - 2).factorial : ℝ)) := by
  classical
  obtain ⟨C, hC, hUpper, hLower, hCompact, _, _, hPower, _, _, _⟩ :=
    sublinear_stable_envelope_complete P a ha
  refine ⟨C, hC, ?_⟩
  intro D hlarge x y hx hy hx0 hy0
  let s := D.stableVertices
  let M := D.carrierComplexity.toNat + D.blocks
  let E := if y = x then 0 else 5 * (D.outsideTopology.toNat + (s.card - 1))
  let z : Fin D.blocks → ℝ := fun i => if i = D.root then x else y
  let F : Fin D.blocks → ℝ := fun i => scalePower (D.genus i) (D.degree i) x
  let F' : Fin D.blocks → ℝ := fun i => scalePower (D.genus i) (D.degree i) (z i)
  let W : Fin D.blocks → ℝ := fun i => WP.TightSeparating.gammaWeight (complexity (D.genus i) (D.degree i))
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 < C := by linarith
  have hg : 1 ≤ D.g := by omega
  have hgS : Stable D.g 1 := by unfold Stable; omega
  have hxC : x ∈ Ioo 0 xCritical := ⟨hx0, hx.2.trans_lt ha.2⟩
  have hyC : y ∈ Ioo 0 xCritical := ⟨hy0, hy.2.trans_lt ha.2⟩
  have hzC (i : Fin D.blocks) : z i ∈ Ioo 0 xCritical := by
    dsimp [z]
    split_ifs
    · exact hxC
    · exact hyC
  have hs (i : Fin D.blocks) (hi : i ∈ s) :=
    (allocation_scalar_budgets D).2.2.2.2.2.2.2.2 i hi
  have hroot : D.root ∈ s := mem_filter.mpr ⟨mem_univ _, D.root_stable_before_cusps⟩
  have hF (i : Fin D.blocks) : 0 < F i :=
    scalePower_pos _ _ _
      ((inv_pos.mpr hC0).trans_le (hCompact x hx).2.2.2.1)
      ((inv_pos.mpr hC0).trans_le (hCompact x hx).2.1.1)
  have hPar : 0 < scalePower D.g 1 x :=
    scalePower_pos _ _ _
      ((inv_pos.mpr hC0).trans_le (hCompact x hx).2.2.2.1)
      ((inv_pos.mpr hC0).trans_le (hCompact x hx).2.1.1)
  have hW (i : Fin D.blocks) (hi : i ∈ s) : 0 < W i :=
    WP.TightSeparating.gammaWeight_pos _ (hs i hi).2
  have hWPar : 0 < WP.TightSeparating.gammaWeight (complexity D.g 1) :=
    WP.TightSeparating.gammaWeight_pos _ (by unfold complexity; omega)
  have hmove : (∏ i ∈ s, F' i) ≤ C ^ E * (∏ i ∈ s, F i) := by
    by_cases hyx : y = x
    · simp [F', F, z, E, hyx]
    have hzero (i : Fin D.blocks) (hi : i ∈ s.erase D.root) : i ≠ D.root := ne_of_mem_erase hi
    have hrooteq : F' D.root = F D.root := by simp [F', F, z]
    have hcost : (∏ i ∈ s.erase D.root, F' i) ≤
        ∏ i ∈ s.erase D.root, (C ^ (5 * complexity (D.genus i) (D.degree i)) * F i) := by
      apply prod_le_prod₀
      · intro i hi
        simp only [F', z, ite_eq_right (hzero i hi)]
        apply (scalePower_pos _ _ _ _ _).le
        · exact (inv_pos.mpr hC0).trans_le (hCompact y hy).2.2.2.1
        · exact (inv_pos.mpr hC0).trans_le (hCompact y hy).2.1.1
      · intro i hi
        simp only [F', z, ite_eq_right (hzero i hi), F]
        exact scalePower_moved_le _ _ (hs i (mem_of_mem_erase hi)).1 C x y hC1
          (hCompact x hx).2.2.2 (hCompact y hy).2.2.2 (hCompact x hx).2.1 (hCompact y hy).2.1
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
      outside_complexity_sum D] at hcost
    rw [← prod_erase_mul _ _ hroot, hrooteq, ← prod_erase_mul s F hroot,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa only [E, hyx, ite_false] using hcost) (hF _).le
  have hNum :
      (∏ i ∈ s, markedF P (D.genus i) (D.degree i) (z i)) ≤
        C ^ s.card * ((∏ i ∈ s, F' i) * ∏ i ∈ s, W i) := by
    calc
      _ ≤ ∏ i ∈ s, C * (F' i * W i) := by
        apply prod_le_prod₀
        · intro i hi
          exact (marked_real_positive P _ _ (D.degree_pos i) _ (hzC i)).le
        · intro i hi
          rw [← literalScale_eq_scalePower]
          exact hUpper _ _ (hs i hi).1 _ ⟨(hzC i).1.le, (hzC i).2⟩
      _ = _ := by rw [prod_mul_distrib, prod_const, prod_mul_distrib]
  have hDen := hLower _ hgS _ ⟨hx0.le, hxC.2⟩
  rw [literalScale_eq_scalePower] at hDen
  have hDen0 : 0 < C⁻¹ * (scalePower D.g 1 x * WP.TightSeparating.gammaWeight (complexity D.g 1)) :=
    mul_pos (inv_pos.mpr hC0) (mul_pos hPar hWPar)
  have hNum0 : 0 ≤ ∏ i ∈ s, markedF P (D.genus i) (D.degree i) (z i) :=
    prod_nonneg fun i _ => (marked_real_positive P _ _ (D.degree_pos i) _ (hzC i)).le
  have hWProd : 0 ≤ ∏ i ∈ s, W i := prod_nonneg fun i hi => (hW i hi).le
  have hPQ : (∏ i ∈ s, F' i) / scalePower D.g 1 x ≤ C ^ (3 * M + E) := by
    calc
      _ ≤ (C ^ E * ∏ i ∈ s, F i) / scalePower D.g 1 x :=
        div_le_div_of_nonneg_right hmove hPar.le
      _ = C ^ E * ((∏ i ∈ s, F i) / scalePower D.g 1 x) := mul_div_assoc _ _ _
      _ ≤ C ^ E * C ^ (3 * M) := mul_le_mul_of_nonneg_left (hPower D hg x hx) (by positivity)
      _ = _ := by rw [← pow_add, add_comm]
  let T := (∏ i ∈ s, ((complexity (D.genus i) (D.degree i) - 1).factorial : ℝ)) /
    ((2 * D.g - 2).factorial : ℝ)
  have hT : 0 ≤ T := div_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity)
  change (∏ i ∈ s, markedF P (D.genus i) (D.degree i) (z i)) / markedF P D.g 1 x ≤
    C ^ (3 * M + s.card + 2 + E) * Real.sqrt (s.card : ℝ) * T
  calc
    _ ≤ (C ^ s.card * ((∏ i ∈ s, F' i) * ∏ i ∈ s, W i)) /
        (C⁻¹ * (scalePower D.g 1 x * WP.TightSeparating.gammaWeight (complexity D.g 1))) :=
      (div_le_div_of_nonneg_left hNum0 hDen0 hDen).trans (div_le_div_of_nonneg_right hNum hDen0.le)
    _ = C ^ (s.card + 1) * ((∏ i ∈ s, F' i) / scalePower D.g 1 x) *
        ((∏ i ∈ s, W i) / WP.TightSeparating.gammaWeight (complexity D.g 1)) := by
      rw [mul_div_mul_comm, mul_div_mul_comm, div_inv_eq_mul, pow_succ]
      ring
    _ ≤ C ^ (s.card + 1) * C ^ (3 * M + E) * (2 * Real.sqrt (s.card : ℝ) * T) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hPQ (by positivity))
        (allocation_gamma_quotient D hlarge) (div_nonneg hWProd hWPar.le) (by positivity)
    _ ≤ C ^ (s.card + 1) * C ^ (3 * M + E) * (C * Real.sqrt (s.card : ℝ) * T) := by
      gcongr; linarith
    _ = _ := by
      rw [show 3 * M + s.card + 2 + E = (s.card + 1) + (3 * M + E) + 1 by omega,
        pow_add, pow_add, pow_one]
      ring

end WP.V5.Stage1.SublinearEnvelope
