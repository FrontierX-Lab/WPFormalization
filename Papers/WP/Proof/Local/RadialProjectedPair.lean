import Papers.WP.Proof.Local.RadialRepointLaw
import Batteries.Tactic.OpenPrivate

/-! Two-point and translated label laws on the actual continuous subsequential limit. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open SignedPlaneTree OddBridge LimitComparison Boltzmann
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.BC
open Measure

open private extend_eq from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeQuotientScalar

abbrev UnitPair := C(I, ℝ) × C(I, ℝ)
abbrev RealCode := C(ℝ, ℝ) × C(ℝ, ℝ)

def unitPairDistance (p : UnitPair × I × I) : ℝ :=
  (chainEDistance (finiteTreeSame 1 (extend p.1.1)) (finiteCost 1 (extend p.1.2))
    p.2.1 p.2.2).toReal

open private contourDistance measurable_contourDistance from
Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteSnakeUniformDistances

theorem measurable_unitPairDistance : Measurable unitPairDistance := by
  have h := measurable_extendDurationPath (zero_le_one : (0 : ℝ) ≤ 1)
  let f (p : UnitPair × I × I) : RealCode × I × I :=
    ((extend p.1.1, extend p.1.2), p.2)
  have hf : Measurable f :=
    ((h.comp measurable_fst.fst).prodMk (h.comp measurable_fst.snd)).prodMk measurable_snd
  change Measurable ((fun p : RealCode × I × I => contourDistance p.1 p.2.1 p.2.2) ∘ f)
  exact measurable_contourDistance.comp hf

theorem unitPairDistance_eq (p : RealCode) (s t : I) :
    unitPairDistance (unitSnakePair p, s, t) = (chainEDistance (finiteTreeSame 1 p.1)
      (finiteCost 1 p.2) s t).toReal := by
  let E := extend (originalNormalizedRadialUnitPath p.1)
  let Z := extend (originalNormalizedRadialUnitPath p.2)
  have he : finiteTreeSame 1 E = finiteTreeSame 1 p.1 := by
    funext a b
    have hc : EqOn E p.1 (uIcc (a : ℝ) b) :=
      (extend_eq p.1).mono (uIcc_subset_Icc a.property b.property)
    change (E a + E b - 2 * sInf (E '' uIcc (a : ℝ) b) = 0) =
      (p.1 a + p.1 b - 2 * sInf (p.1 '' uIcc (a : ℝ) b) = 0)
    rw [hc.image_eq, hc left_mem_uIcc, hc right_mem_uIcc]
  have hz : finiteCost 1 Z = finiteCost 1 p.2 := by
    funext a b
    exact congrArg ENNReal.ofReal (circleLabelCost_eqOn_unit (extend_eq p.2) a b)
  change (chainEDistance (finiteTreeSame 1 E) (finiteCost 1 Z) s t).toReal = _
  rw [he, hz]

def labelRadius (p : UnitPair × I) : ℝ := p.1.2 p.2 + pathNegativeMinimum p.1.2

theorem measurable_labelRadius : Measurable labelRadius := by
  unfold labelRadius
  exact (show Continuous (fun p : UnitPair × I => p.1.2 p.2) by fun_prop).measurable.add
    (pathNegativeMinimum_lipschitz.continuous.measurable.comp measurable_fst.snd)

theorem labelRadius_law :
    (unitSnakePairLaw.toMeasure.prod (volume : Measure I)).map labelRadius =
      normalizedFiniteSnakeLaw.toMeasure.map (fun w : RealCode => -minimumLabelValue w.2) := by
  let S := normalizedFiniteSnakeLaw.toMeasure
  have h : (S.prod (volume : Measure I)).map (Prod.map unitSnakePair id) =
      unitSnakePairLaw.toMeasure.prod volume := by
    rw [← map_prod_map _ _ continuous_unitSnakePair.measurable measurable_id, Measure.map_id]
    rfl
  rw [← h, Measure.map_map measurable_labelRadius
    (continuous_unitSnakePair.measurable.prodMap measurable_id),
    ← normalizedFiniteSnakeLaw_minimumRootDistance_law]
  have ht : ∀ᵐ w ∂S, ∀ s t : I, finiteTreeSame 1 w.1 s t → w.2 s = w.2 t :=
    finiteSnakeLifetimeLabelLaw_ae_treeLabels zero_le_one normalizedExcursionRadialBridgeLaw
      ae_holder_normalizedExcursionRadialBridgeLaw
  apply Measure.map_congr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae ht]
    with x hx
  change x.1.2 x.2 + pathNegativeMinimum (unitHead x.1) = originalMinimumRootDistance x
  rw [unitHead_minimum, ← sub_eq_add_neg]
  exact (originalFiniteSnake_chainDistance_firstMinimum _ _ hx x.2).symm

theorem unitPairDistance_law :
    (unitSnakePairLaw.toMeasure.prod (volume : Measure (I × I))).map unitPairDistance =
      (normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure I)).map
        originalZeroRootDistance := by
  have h : (normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure (I × I))).map
      (Prod.map unitSnakePair id) = unitSnakePairLaw.toMeasure.prod volume := by
    rw [← map_prod_map _ _ continuous_unitSnakePair.measurable measurable_id, Measure.map_id]
    rfl
  rw [← h, Measure.map_map measurable_unitPairDistance
    (continuous_unitSnakePair.measurable.prodMap measurable_id)]
  refine Eq.trans ?_ original_uniformRoot_pair_scalar
  exact congrArg (Measure.map · _) (funext fun p => unitPairDistance_eq p.1 p.2.1 p.2.2)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
