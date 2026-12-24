import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenModelTailReadout

/-! The same analytic model correction works across the pinched cusp:
one moving marked row and the two unchanged ordinary width-one rows. -/

noncomputable section
set_option autoImplicit false

open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open scoped NNReal BigOperators MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

/-- Sum of the actual marked and two ordinary model corrections. -/
def physicalTotalCyclicGreenTail (ell : ℝ≥0) (A B : ℝ)
    (W V : ℝ → ℝ) (z : ℂ) : ℂ :=
  physicalCyclicGreenTail ell A W z + 2 * physicalCyclicGreenTail 0 B V z

set_option maxHeartbeats 600000 in
-- The joint parameter bridge has two measured complex integrals.
/-- The matched total model correction is jointly continuous through the
original marked cusp at zero, and holomorphic at each fixed waist. -/
theorem physical_total_cyclic_green_tail_joint_analytic
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (W V : ℝ → ℝ)
    (hW : Continuous W) (hV : Continuous V)
    (hWBound : ∀ a, ‖W a‖ ≤ 1) (hVBound : ∀ a, ‖V a‖ ≤ 1) :
    (∀ ell, AnalyticOnNhd ℂ (physicalTotalCyclicGreenTail ell A B W V) {z | 1 / 2 < z.re}) ∧
    ContinuousOn (fun p : ℝ≥0 × ℂ => physicalTotalCyclicGreenTail p.1 A B W V p.2)
      {p | 1 / 2 < p.2.re} := by
  constructor
  · intro ell
    have hConstant : AnalyticOnNhd ℂ (fun _ : ℂ => (2 : ℂ)) {z | 1 / 2 < z.re} :=
      analyticOnNhd_const
    have hMark := physical_cyclic_green_tail_analyticOnNhd ell A hA W hW.measurable hWBound
    have hOrd := physical_cyclic_green_tail_analyticOnNhd 0 B hB V hV.measurable hVBound
    exact hMark.add (hConstant.mul hOrd)
  · let U : Set (ℝ≥0 × ℂ) := {p | 1 / 2 < p.2.re}
    let S : Set ℂ := {z | 1 / 2 < z.re}
    have hMap : MapsTo (Prod.snd : ℝ≥0 × ℂ → ℂ) U S := fun _ hp => hp
    have hMark := physical_cyclic_green_tail_continuousOn A hA W hW hWBound
    have hOrdAn : AnalyticOnNhd ℂ (physicalCyclicGreenTail 0 B V) S :=
      physical_cyclic_green_tail_analyticOnNhd 0 B hB V hV.measurable hVBound
    have hOrd : ContinuousOn (fun p : ℝ≥0 × ℂ => physicalCyclicGreenTail 0 B V p.2) U :=
      hOrdAn.continuousOn.comp continuous_snd.continuousOn hMap
    have hConstant : ContinuousOn (fun _ : ℝ≥0 × ℂ => (2 : ℂ)) U := continuousOn_const
    exact hMark.add (hConstant.mul hOrd)

private theorem physical_total_tail_difference (ell : ℝ≥0) (A B : ℝ) (W V : ℝ → ℝ)
    (r w : ℂ) :
    (physicalTotalCyclicGreenTail ell A B W V r - physicalTotalCyclicGreenTail ell A B W V w).re =
      (physicalCyclicGreenTail ell A W r - physicalCyclicGreenTail ell A W w).re +
      2 * (physicalCyclicGreenTail 0 B V r - physicalCyclicGreenTail 0 B V w).re := by
  unfold physicalTotalCyclicGreenTail
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re]
  norm_num
  ring

/-- The two complete ordinary cusp corrections and the one true positive
marked correction sum to the joint scalar family on the initial ray. -/
theorem physical_positive_model_complement_sum {ι : Type*} [Fintype ι]
    (hCard : Fintype.card ι = 2) (ell : ℝ≥0) (A B : ℝ) (W V : ℝ → ℝ) (r w : ℂ)
    (E : Option ι → ℝ)
    (hMark : E none =
      (physicalCyclicGreenTail ell A W r - physicalCyclicGreenTail ell A W w).re)
    (hOrd : ∀ i, E (some i) =
      (physicalCyclicGreenTail 0 B V r - physicalCyclicGreenTail 0 B V w).re) :
    (∑ i, E i) =
      (physicalTotalCyclicGreenTail ell A B W V r -
        physicalTotalCyclicGreenTail ell A B W V w).re := by
  rw [Fintype.sum_option,hMark,physical_total_tail_difference]
  simp only [hOrd,Finset.sum_const,Finset.card_univ,hCard,nsmul_eq_mul,
    Nat.cast_ofNat]

/-- At the cofinite endpoint the same scalar family counts the marked
new cusp exactly once and the original ordinary cusps twice. -/
theorem physical_zero_model_complement_sum {ι : Type*} [Fintype ι]
    (hCard : Fintype.card ι = 3) (marked : ι)
    (A B : ℝ) (W V : ℝ → ℝ) (r w : ℂ) (E : ι → ℝ)
    (hMark : E marked = (physicalCyclicGreenTail 0 A W r - physicalCyclicGreenTail 0 A W w).re)
    (hOrd : ∀ i ≠ marked, E i =
      (physicalCyclicGreenTail 0 B V r - physicalCyclicGreenTail 0 B V w).re) :
    (∑ i, E i) =
      (physicalTotalCyclicGreenTail 0 A B W V r - physicalTotalCyclicGreenTail 0 A B W V w).re := by
  classical
  rw [← Finset.add_sum_erase Finset.univ E (Finset.mem_univ marked),hMark,
    physical_total_tail_difference]
  have hEq : (∑ i ∈ Finset.univ.erase marked, E i) =
      (∑ _i ∈ Finset.univ.erase marked,
        (physicalCyclicGreenTail 0 B V r - physicalCyclicGreenTail 0 B V w).re) :=
    Finset.sum_congr rfl (fun i hi => hOrd i (Finset.ne_of_mem_erase hi))
  have hN : (Finset.univ.erase marked).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ marked),Finset.card_univ,hCard]
  rw [hEq,Finset.sum_const,hN]
  norm_num

section ActualCuspWeights

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem canonical_cusp_height_outside_region (j : ParabolicCuspClass Γ)
    (γ : primitiveParabolics Γ)
    (hRegion : displacementRegion γ.val (1 / 4) =
      displacementRegion (cuspClassPrimitive Γ j).val (1 / 4))
    (x : ℍ) (hx : x ∉ displacementRegion γ.val (1 / 4)) :
    ((classUnitFrame Γ j)⁻¹ • x).im ≤ uniformHeight (1 / 4) := by
  rw [hRegion,classUnitFrame_displacement_iff Γ j x (1 / 4) (by norm_num)] at hx
  exact le_of_not_gt hx

/-- The actual marked cofinite cusp uses the same signed-area coefficient
as the nearby positive marked collar, with the same two cutoffs. -/
theorem original_marked_cusp_soft_complement_weight (j : ParabolicCuspClass Γ)
    (γ : primitiveParabolics Γ)
    (hRegion : displacementRegion γ.val (1 / 4) =
      displacementRegion (cuspClassPrimitive Γ j).val (1 / 4))
    (χQ : OrbitSurface Γ → ℝ)
    (hχ : ∀ x ∈ displacementRegion (cuspClassPrimitive Γ j).val (1 / 4),
      χQ (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff (-(1 / 32)) (-(1 / 64))
        (-1 / ((classUnitFrame Γ j)⁻¹ • x).im))
    (x : ℍ) :
    let V := displacementRegion γ.val (1 / 4)
    let a := ((classUnitFrame Γ j)⁻¹ • x).im⁻¹
    signedAreaGreenComplementWeight (-(1 / 32)) (-(1 / 64)) a =
      1 - (actualGreenEndCutoffLift V χQ x)^2 := by
  intro V a
  let y (z : ℍ) := ((classUnitFrame Γ j)⁻¹ • z).im
  have hy (z : ℍ) : 0 < y z := ((classUnitFrame Γ j)⁻¹ • z).im_pos
  apply physical_signed_area_green_lift_weight V χQ (fun z => (y z)⁻¹)
    (-(1 / 32)) (-(1 / 64)) (by norm_num)
  · intro z hz
    change z ∈ displacementRegion γ.val (1 / 4) at hz
    rw [hRegion] at hz
    simpa only [neg_div,one_div] using hχ z hz
  · intro z hz
    have hY := canonical_cusp_height_outside_region j γ hRegion z hz
    have hY0 : 0 < uniformHeight (1 / 4) := (hy z).trans_le hY
    have hFloor := (inv_le_inv₀ hY0 (hy z)).mpr hY
    have hc : (1 / 32 : ℝ) ≤ (uniformHeight (1 / 4))⁻¹ := by
      simp only [uniformHeight,one_div,inv_inv]
      linarith only [Real.self_le_sinh_iff.mpr (by norm_num : 0 ≤ (1 / 4 : ℝ))]
    exact neg_le_neg (hc.trans hFloor)

/-- The actual ordinary cusp height profile agrees everywhere with
the complete reciprocal-height soft complement of the same cutoff. -/
theorem original_ordinary_cusp_soft_complement_weight (j : ParabolicCuspClass Γ)
    (γ : primitiveParabolics Γ)
    (hRegion : displacementRegion γ.val (1 / 4) =
      displacementRegion (cuspClassPrimitive Γ j).val (1 / 4))
    (e m : ℝ) (he : 0 < e) (hem : e < m) (hm : m < 1 / 4)
    (χQ : OrbitSurface Γ → ℝ)
    (hχ : ∀ x ∈ displacementRegion (cuspClassPrimitive Γ j).val (1 / 4),
      χQ (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff (uniformHeight m)
        (uniformHeight e) ((classUnitFrame Γ j)⁻¹ • x).im)
    (x : ℍ) :
    let U := displacementRegion γ.val (1 / 4)
    let a := ((classUnitFrame Γ j)⁻¹ • x).im⁻¹
    unitCuspGreenComplementWeight (uniformHeight m) (uniformHeight e) a =
      1 - (actualGreenEndCutoffLift U χQ x)^2 := by
  intro U a
  have hMono (l r : ℝ) (hl : 0 < l) (h : l < r) : uniformHeight r < uniformHeight l := by
    unfold uniformHeight
    exact one_div_lt_one_div_of_lt (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hl))
      (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr h) (by norm_num))
  let y (z : ℍ) := ((classUnitFrame Γ j)⁻¹ • z).im
  have hy (z : ℍ) : 0 < y z := ((classUnitFrame Γ j)⁻¹ • z).im_pos
  have hHei : 0 < uniformHeight e := by
    unfold uniformHeight
    exact one_div_pos.mpr (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))
  apply physical_unit_cusp_green_lift_weight U χQ (fun z => (y z)⁻¹)
    (uniformHeight m) (uniformHeight e) hHei (hMono e m he hem)
    (fun z => inv_pos.mpr (hy z))
  · intro z hz
    change z ∈ displacementRegion γ.val (1 / 4) at hz
    rw [hRegion] at hz
    simpa only [inv_inv] using hχ z hz
  · intro z hz
    rw [inv_inv]
    exact (canonical_cusp_height_outside_region j γ hRegion z hz).trans
      (hMono m (1 / 4) (he.trans hem) hm).le

end ActualCuspWeights

end WP.V5.Spectral.SchulzeExact
