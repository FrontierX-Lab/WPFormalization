import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddBridgeFiniteDimensional
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddScaled
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVervaatMinimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeRootedExcursionLaw
import Batteries.Tactic.OpenPrivate

/-! The uniform ordered shape gives the actual normalized radial excursion
in continuous path space after the odd bridge time change. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge

open Filter MeasureTheory Set WP.V5.Brownian.BC WP.V5.Brownian.BC.OrdinaryOffspring
open WP.V5.Brownian.TangentCoding
open scoped _root_.Topology unitInterval

open private shiftedAtMinimum_smul from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeRootedExcursionLaw

private abbrev P := C(I, ℝ)
private abbrev Q := P × AddCircle (1 : ℝ)
private abbrev rot := Function.uncurry actualArityBridgeCircularRotation

private theorem hScale : 0 < arityScale :=
  Real.sqrt_pos_of_pos (actualBCMarkedProjectionVariance_pos (1, 0) (Or.inl one_ne_zero))

def scaledPathLaw (m : ℕ) : ProbabilityMeasure P :=
  ⟨((uniform m).map (fun w => arityScale • w.rootedPath.1)).toMeasure, inferInstance⟩

theorem scaledPathLaw_limit :
    Tendsto scaledPathLaw atTop (𝓝 (actualMarkedBridgeWienerLaw 0)) :=
  tendsto_scaled_odd_path odd_path_char_limit

private def attached (m : ℕ) := (scaledPathLaw m).map actualArityBridgeAttachMinimum

private theorem attached_fst (m : ℕ) : (attached m).map Prod.fst = scaledPathLaw m := by
  apply Subtype.ext
  change (((scaledPathLaw m : Measure P).map actualArityBridgeAttachMinimum).map Prod.fst) = _
  rw [Measure.map_map continuous_fst.measurable measurable_actualArityBridgeAttachMinimum]
  exact Measure.map_id

private theorem attached_limit :
    Tendsto (fun m => (attached m).map rot) atTop
      (𝓝 (((actualMarkedBridgeWienerLaw 0).map actualArityBridgeAttachMinimum).map rot)) := by
  apply actualArityBridgeMinimum_rotated_weak_limit
  · simp_rw [attached_fst]
    exact scaledPathLaw_limit
  · simp_rw [attached_fst]
    have ht := isTightMeasureSet_of_isCompact_closure
      scaledPathLaw_limit.isCompact_insert_range.closure
    refine ht.subset ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨scaledPathLaw m, Or.inr (mem_range_self m), rfl⟩
  · intro ε hε
    refine Eventually.of_forall (fun m => ?_)
    change ∀ᵐ p ∂(scaledPathLaw m : Measure P).map actualArityBridgeAttachMinimum,
      actualArityBridgeCircularGap p ≤ ε
    rw [ae_map_iff measurable_actualArityBridgeAttachMinimum.aemeasurable
      (measurableSet_le continuous_actualArityBridgeCircularGap.measurable measurable_const)]
    exact ae_of_all _ fun x => le_trans
      ((actualArityBridgeCircularGap_eq_zero_iff x _).mpr
        (actualArityBridgeCircularMinimum_minimizes x)).le hε.le

private instance inhabitedShape (m : ℕ) : Nonempty (PlaneShape m) :=
  ⟨(uniformPlaneLabelledTree m).support_nonempty.choose.1⟩

def centeredShapeLaw (m : ℕ) : ProbabilityMeasure P :=
  ⟨((PMF.uniformOfFintype (PlaneShape m)).map centeredShapePath).toMeasure, inferInstance⟩

private def unscale (x : P) : P := arityScale⁻¹ • x

private theorem continuous_unscale : Continuous unscale := by unfold unscale; fun_prop

private theorem unscale_shift {m : ℕ} (hm : 0 < m) (w : OddBridge m) :
    unscale (shiftedAtMinimum (arityScale • w.rootedPath.1)) =
      centeredShapePath (vervaat m w).1 := by
  rw [shiftedAtMinimum_smul arityScale hScale, unscale, inv_smul_smul₀ hScale.ne']
  change rot (actualArityBridgeAttachMinimum w.rootedPath.1) = _
  rw [rootedPath_attach hm]
  exact w.rootedPath_rotate

private theorem attached_shape (m : ℕ) (hm : 0 < m) :
    ((attached m).map rot).map unscale = centeredShapeLaw m := by
  apply Subtype.ext
  change ((((scaledPathLaw m : Measure P).map actualArityBridgeAttachMinimum).map rot).map
    unscale) = (((PMF.uniformOfFintype (PlaneShape m)).map centeredShapePath).toMeasure)
  rw [Measure.map_map continuous_actualArityBridgeCircularRotation.measurable
    measurable_actualArityBridgeAttachMinimum, Measure.map_map continuous_unscale.measurable
    (continuous_actualArityBridgeCircularRotation.measurable.comp
      measurable_actualArityBridgeAttachMinimum)]
  change (((uniform m).map (fun w => arityScale • w.rootedPath.1)).toMeasure.map
    (unscale ∘ shiftedAtMinimum)) = _
  have hS : Measurable shiftedAtMinimum :=
    continuous_actualArityBridgeCircularRotation.measurable.comp
      measurable_actualArityBridgeAttachMinimum
  rw [PMF.toMeasure_map _ _ (continuous_unscale.measurable.comp hS),
    ← uniform_shape m, PMF.map_comp, PMF.map_comp]
  exact congrArg PMF.toMeasure (congrArg (fun f => (uniform m).map f)
    (funext fun w => unscale_shift hm w))

/-- Functional convergence to the original normalized excursion used by
the continuous Brownian snake, without any scaling limit assumption. -/
theorem centeredShapeLaw_limit :
    Tendsto centeredShapeLaw atTop
      (𝓝 (normalizedExcursionRadialBridgeLaw.map originalNormalizedRadialUnitPath)) := by
  have he : (((actualMarkedBridgeWienerLaw 0).map actualArityBridgeAttachMinimum).map rot).map
      unscale = normalizedExcursionRadialBridgeLaw.map originalNormalizedRadialUnitPath := by
    apply Subtype.ext
    change ((((actualMarkedBridgeWienerLaw 0 : Measure P).map actualArityBridgeAttachMinimum).map
      rot).map unscale) = normalizedExcursionRadialBridgeLaw.toMeasure.map _
    rw [Measure.map_map continuous_actualArityBridgeCircularRotation.measurable
      measurable_actualArityBridgeAttachMinimum]
    change (((actualMarkedBridgeWienerLaw 0 : Measure P).map shiftedAtMinimum).map unscale) = _
    have hs : Measurable (fun e => arityScale • originalNormalizedRadialUnitPath e) :=
      (measurable_const (a := arityScale)).smul measurable_originalNormalizedRadialUnitPath
    rw [actual_minimumRootedArityBridge_excursion_path_law,
      Measure.map_map continuous_unscale.measurable hs]
    congr 1
    funext e
    exact inv_smul_smul₀ hScale.ne' _
  rw [← he]
  apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ attached_limit
    continuous_unscale).congr'
  exact (eventually_gt_atTop 0).mono (fun m hm => attached_shape m hm)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
