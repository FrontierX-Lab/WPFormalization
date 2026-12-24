import Papers.WP.Proof.Geometry.ActualFilledNormal.ObservedFilledBall
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassObservedFilledBall
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.NativePointArea
import Papers.WP.Proof.Geometry.ProperMeasuredZero.Relations

/-! The original effective PSL measured ball and the literal old SL measured
ball carry the same metric, root and physical area. Apply exact filling locality
to equality of the original compact GHP observations. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.Statements
open WP.V5.Local.Representation (SurfaceGroup)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel WP.V5.MeasuredGeometry
open WP.V5.Spectral.FilledWeightArea WP.V5.Geometry.ConformalNormal WP.V5.Spectral.CuspDisk
open WP.V5.Spectral.ModifiedArea

private def restrictBallEquiv {α β : Type} [MetricSpace α] [MetricSpace β]
    (e : α ≃ᵢ β) (x : α) (r : ℝ) : closedBall x r ≃ᵢ closedBall (e x) r where
  toEquiv :=
    { toFun := fun z => ⟨e z.val, by rw [mem_closedBall,e.dist_eq]; exact z.property⟩
      invFun := fun w => ⟨e.symm w.val, by
        rw [mem_closedBall,← e.dist_eq,e.apply_symm_apply]
        exact w.property⟩
      left_inv := fun z => Subtype.ext (e.symm_apply_apply z.val)
      right_inv := fun w => Subtype.ext (e.apply_symm_apply w.val) }
  isometry_toFun := Isometry.of_dist_eq (fun x y => e.dist_eq x.val y.val)

private theorem restrictBallEquiv_map {α β : Type} [MetricSpace α] [MetricSpace β]
    [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α] [BorelSpace β]
    (e : α ≃ᵢ β) (x : α) (r : ℝ) (μ : Measure α) (ν : Measure β)
    (h : MeasurePreserving e μ ν) :
    (μ.comap (Subtype.val : closedBall x r → α)).map (restrictBallEquiv e x r) =
      ν.comap (Subtype.val : closedBall (e x) r → β) := by
  let S := closedBall x r
  let T := closedBall (e x) r
  let v : S → α := Subtype.val
  let w : T → β := Subtype.val
  let F := restrictBallEquiv e x r
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  have hw : MeasurableEmbedding w := MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  have hTS : (e : α → β) ⁻¹' T = S := by
    ext z
    change (dist (e z) (e x) ≤ r) ↔ (dist z x ≤ r)
    rw [e.dist_eq]
  change (μ.comap v).map F = ν.comap w
  apply hw.map_injective
  change ((μ.comap v).map F).map w = (ν.comap w).map w
  rw [Measure.map_map hw.measurable F.continuous.measurable]
  change (μ.comap v).map (e ∘ v) = (ν.comap w).map w
  rw [← Measure.map_map h.measurable hv.measurable,
    map_comap_subtype_coe isClosed_closedBall.measurableSet,
    map_comap_subtype_coe isClosed_closedBall.measurableSet]
  change (μ.restrict S).map e = ν.restrict T
  rw [← hTS, ← Measure.restrict_map h.measurable isClosed_closedBall.measurableSet, h.map_eq]

private def nativeOldBallEquiv {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
    (H : QuotientClassicalGeometry) (o : ℍ) (r : ℝ≥0) :
    letI : DiscreteTopology C.lift.group := C.discrete
    AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) (r : ℝ) ≃ᵢ
      closedBallSpace
        (quotientPointedAt H Γ (WP.V5.Local.Representation.projection Γ o)).toPointedMeasured r := by
  letI : DiscreteTopology C.lift.group := C.discrete
  letI := WP.V5.Local.Representation.metricSpaceFromSpecification Γ (H.geometry Γ)
  let e := liftIsometryEquiv Γ C.lift (H.geometry Γ)
  exact restrictBallEquiv e (OrbitSurface.projection C.lift.group o) r

private theorem nativeOldBallEquiv_area {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
    (H : QuotientClassicalGeometry) (o : ℍ) (r : ℝ≥0) :
    letI : DiscreteTopology C.lift.group := C.discrete
    (actualOldClosedBallArea C o r).map (nativeOldBallEquiv C H o r) =
      (closedBallSpace
        (quotientPointedAt H Γ (WP.V5.Local.Representation.projection Γ o)).toPointedMeasured r).measure := by
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  let Q := (quotientPointedAt H Γ (WP.V5.Local.Representation.projection Γ o)).toPointedMeasured
  let e : SLQuotient Γ C.lift ≃ᵢ Q := liftIsometryEquiv Γ C.lift (H.geometry Γ)
  have hE : MeasurePreserving e (OrbitSurface.area C.lift.group) Q.measure :=
    actual_lift_area_preserving Γ C.lift
  exact @restrictBallEquiv_map _ Q inferInstance Q.metric
    inferInstance Q.measurable inferInstance Q.borel e (OrbitSurface.projection C.lift.group o) r _ _ hE

/-- For any two old roots, equality of the original native compact GHP classes
is equality of the filled classes at a fixed radius once both old cusp depths
are bounded and the observation radius is large enough. -/
theorem actual_filled_ball_eq_of_native_quotientBallAt_eq
    (R : ℝ≥0) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ r₀ : ℝ≥0, 0 < r₀ ∧
      ∀ (H : QuotientClassicalGeometry) (Γ Δ : SurfaceGroup) (n m : ℕ)
        (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m),
      letI : DiscreteTopology C.lift.group := C.discrete
      letI : IsCancelSMul C.lift.group ℍ := C.free
      letI : DiscreteTopology D.lift.group := D.discrete
      letI : IsCancelSMul D.lift.group ℍ := D.free
      ∀ (o p : ℍ) (r : ℝ≥0), r₀ ≤ r →
        OrbitSurface.projection C.lift.group o ∈ rootDepthCore C τ →
        OrbitSurface.projection D.lift.group p ∈ rootDepthCore D τ →
        quotientBallAt H Γ (WP.V5.Local.Representation.projection Γ o) r =
          quotientBallAt H Δ (WP.V5.Local.Representation.projection Δ p) r →
        compactBallGHP (sourcePointed C (oldPoint C.lift.group (OrbitSurface.projection C.lift.group o))) R =
          compactBallGHP (sourcePointed D (oldPoint D.lift.group (OrbitSurface.projection D.lift.group p))) R := by
  obtain ⟨r₀,hr₀,hLocal⟩ := actual_filled_ball_measured_isometry_from_large_old_observations R τ hτ
  refine ⟨⟨r₀,hr₀.le⟩,hr₀,?_⟩
  intro H Γ Δ n m C D
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  let : DiscreteTopology D.lift.group := D.discrete
  let : IsCancelSMul D.lift.group ℍ := D.free
  intro o p r hr ho hp hObs
  have heq : Equivalence (fun X Y : CompactPointedMeasured =>
      RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) :=
    ⟨fun X => ProperZero.measured_refl X.toPointedMeasured, fun h => ProperZero.measured_symm h,
      fun h k => ProperZero.measured_trans h k⟩
  have hObs' := heq.eqvGen_iff.mp (Quot.eqvGen_exact hObs)
  change RootedMeasuredIsometry
    (closedBallSpace (quotientPointedAt H Γ (WP.V5.Local.Representation.projection Γ o)).toPointedMeasured r)
    (closedBallSpace (quotientPointedAt H Δ (WP.V5.Local.Representation.projection Δ p)).toPointedMeasured r) at hObs'
  obtain ⟨f,hRoot,hArea⟩ := hObs'
  let eC := nativeOldBallEquiv C H o r
  let eD := nativeOldBallEquiv D H p r
  let F := (eC.trans f).trans eD.symm
  have hFRoot (h : 0 ≤ (r : ℝ)) :
      F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r h) =
        ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r h := by
    apply eD.injective
    change eD (eD.symm (f (eC _))) = eD _
    rw [eD.apply_symm_apply]
    exact hRoot
  have hFArea : (actualOldClosedBallArea C o r).map F = actualOldClosedBallArea D p r := by
    change (actualOldClosedBallArea C o r).map (eD.symm ∘ f ∘ eC) = _
    rw [← Measure.map_map (eD.symm.continuous.measurable) (f.continuous.measurable.comp eC.continuous.measurable),
      ← Measure.map_map f.continuous.measurable eC.continuous.measurable]
    change (((actualOldClosedBallArea C o r).map (nativeOldBallEquiv C H o r)).map f).map eD.symm = _
    rw [nativeOldBallEquiv_area,hArea,← nativeOldBallEquiv_area D H p r]
    change ((actualOldClosedBallArea D p r).map eD).map eD.symm = _
    rw [Measure.map_map eD.symm.continuous.measurable eD.continuous.measurable]
    simp only [Function.comp_def,IsometryEquiv.symm_apply_apply,Measure.map_id']
  exact Quot.sound (hLocal Γ Δ n m C D o p r hr ho hp F hFRoot hFArea)

private def groupNativeOldBallEquiv {Γ : SurfaceGroup} (l : SL2Lift (WP.V5.Local.Representation.Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (H : QuotientClassicalGeometry) (o : ℍ) (r : ℝ≥0) :
    AmbientBall l.group (OrbitSurface.projection l.group o) (r : ℝ) ≃ᵢ
      closedBallSpace
        (quotientPointedAt H Γ (WP.V5.Local.Representation.projection Γ o)).toPointedMeasured r := by
  letI := WP.V5.Local.Representation.metricSpaceFromSpecification Γ (H.geometry Γ)
  let e := liftIsometryEquiv Γ l (H.geometry Γ)
  exact restrictBallEquiv e (OrbitSurface.projection l.group o) r

private theorem groupNativeOldBallEquiv_area {Γ : SurfaceGroup} (l : SL2Lift (WP.V5.Local.Representation.Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (H : QuotientClassicalGeometry) (o : ℍ) (r : ℝ≥0) :
    (WP.V5.Local.ambientBallArea l.group (OrbitSurface.projection l.group o) r).map (groupNativeOldBallEquiv l H o r) =
      (closedBallSpace
        (quotientPointedAt H Γ (WP.V5.Local.Representation.projection Γ o)).toPointedMeasured r).measure := by
  let Q := (quotientPointedAt H Γ (WP.V5.Local.Representation.projection Γ o)).toPointedMeasured
  let e : SLQuotient Γ l ≃ᵢ Q := liftIsometryEquiv Γ l (H.geometry Γ)
  have hE : MeasurePreserving e (OrbitSurface.area l.group) Q.measure :=
    actual_lift_area_preserving Γ l
  exact @restrictBallEquiv_map _ Q inferInstance Q.metric
    inferInstance Q.measurable inferInstance Q.borel e (OrbitSurface.projection l.group o) r _ _ hE

/-- An exact observed compact native PSL ball identifies the two original
SL old measured balls using the same actual representatives under the lifts. -/
theorem actual_native_lifts_ball_equiv_of_quotientBallAt_eq
    (H : QuotientClassicalGeometry) (Γ Δ : SurfaceGroup)
    (l : SL2Lift (WP.V5.Local.Representation.Deck Γ))
    (m : SL2Lift (WP.V5.Local.Representation.Deck Δ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]
    (o p : ℍ) (r : ℝ≥0)
    (hObs : quotientBallAt H Γ (WP.V5.Local.Representation.projection Γ o) r =
      quotientBallAt H Δ (WP.V5.Local.Representation.projection Δ p) r) :
    Nonempty (WP.V5.Local.AmbientBallEquiv l.group m.group
      (OrbitSurface.projection l.group o) (OrbitSurface.projection m.group p) r r.coe_nonneg) := by
  have heq : Equivalence (fun X Y : CompactPointedMeasured =>
      RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) :=
    ⟨fun X => ProperZero.measured_refl X.toPointedMeasured, fun h => ProperZero.measured_symm h,
      fun h k => ProperZero.measured_trans h k⟩
  have hObs' := heq.eqvGen_iff.mp (Quot.eqvGen_exact hObs)
  change RootedMeasuredIsometry
    (closedBallSpace (quotientPointedAt H Γ (WP.V5.Local.Representation.projection Γ o)).toPointedMeasured r)
    (closedBallSpace (quotientPointedAt H Δ (WP.V5.Local.Representation.projection Δ p)).toPointedMeasured r) at hObs'
  obtain ⟨f,hRoot,hArea⟩ := hObs'
  let eC := groupNativeOldBallEquiv l H o r
  let eD := groupNativeOldBallEquiv m H p r
  let F := (eC.trans f).trans eD.symm
  have hFRoot (h : 0 ≤ (r : ℝ)) :
      F (ambientBallRoot l.group (OrbitSurface.projection l.group o) r h) =
        ambientBallRoot m.group (OrbitSurface.projection m.group p) r h := by
    apply eD.injective
    change eD (eD.symm (f (eC _))) = eD _
    rw [eD.apply_symm_apply]
    exact hRoot
  have hFArea : (WP.V5.Local.ambientBallArea l.group (OrbitSurface.projection l.group o) r).map F = WP.V5.Local.ambientBallArea m.group (OrbitSurface.projection m.group p) r := by
    change (WP.V5.Local.ambientBallArea l.group (OrbitSurface.projection l.group o) r).map (eD.symm ∘ f ∘ eC) = _
    rw [← Measure.map_map (eD.symm.continuous.measurable) (f.continuous.measurable.comp eC.continuous.measurable),
      ← Measure.map_map f.continuous.measurable eC.continuous.measurable]
    change (((WP.V5.Local.ambientBallArea l.group (OrbitSurface.projection l.group o) r).map (groupNativeOldBallEquiv l H o r)).map f).map eD.symm = _
    rw [groupNativeOldBallEquiv_area,hArea,← groupNativeOldBallEquiv_area m H p r]
    change ((WP.V5.Local.ambientBallArea m.group (OrbitSurface.projection m.group p) r).map eD).map eD.symm = _
    rw [Measure.map_map eD.symm.continuous.measurable eD.continuous.measurable]
    simp only [Function.comp_def,IsometryEquiv.symm_apply_apply,Measure.map_id']
  exact ⟨⟨F,hFRoot r.coe_nonneg,⟨F.continuous.measurable,hFArea⟩⟩⟩

/-- Shallow-root classification is identical on the two exact original
native old ball observations. -/
theorem group_root_shallow_iff_of_quotientBallAt_eq
    (H : QuotientClassicalGeometry) (Γ Δ : SurfaceGroup)
    (l : SL2Lift (WP.V5.Local.Representation.Deck Γ))
    (m : SL2Lift (WP.V5.Local.Representation.Deck Δ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]
    (o p : ℍ) (r : ℝ≥0) (hr : 0 < r) (τ : ℝ)
    (hLarge : rootDepthParameter τ ≤ (r:ℝ))
    (hObs : quotientBallAt H Γ (WP.V5.Local.Representation.projection Γ o) r =
      quotientBallAt H Δ (WP.V5.Local.Representation.projection Δ p) r) :
    OrbitSurface.projection l.group o ∈ groupRootDepthCore l.group τ ↔
      OrbitSurface.projection m.group p ∈ groupRootDepthCore m.group τ := by
  obtain ⟨F⟩ := actual_native_lifts_ball_equiv_of_quotientBallAt_eq H Γ Δ l m o p r hObs
  exact group_root_shallow_iff_of_old_ball l.group m.group (by exact_mod_cast hr) τ hLarge F.isometry F.root

/-- For any two old roots, equality of the original native compact GHP classes
is equality of the filled classes at a fixed radius once both old cusp depths
are bounded and the observation radius is large enough. -/
theorem group_filled_ball_eq_of_native_quotientBallAt_eq
    (R : ℝ≥0) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ r₀ : ℝ≥0, 0 < r₀ ∧
      ∀ (H : QuotientClassicalGeometry) (Γ Δ : SurfaceGroup)
        (l : SL2Lift (WP.V5.Local.Representation.Deck Γ))
        (m : SL2Lift (WP.V5.Local.Representation.Deck Δ))
        [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
        [DiscreteTopology m.group] [IsCancelSMul m.group ℍ],
      ∀ (o p : ℍ) (r : ℝ≥0), r₀ ≤ r →
        OrbitSurface.projection l.group o ∈ groupRootDepthCore l.group τ →
        OrbitSurface.projection m.group p ∈ groupRootDepthCore m.group τ →
        quotientBallAt H Γ (WP.V5.Local.Representation.projection Γ o) r =
          quotientBallAt H Δ (WP.V5.Local.Representation.projection Δ p) r →
        compactBallGHP (groupPointed l.group (oldPoint l.group (OrbitSurface.projection l.group o))) R =
          compactBallGHP (groupPointed m.group (oldPoint m.group (OrbitSurface.projection m.group p))) R := by
  obtain ⟨r₀,hr₀,hLocal⟩ := group_filled_ball_measured_isometry_from_large_old_observations R τ hτ
  refine ⟨⟨r₀,hr₀.le⟩,hr₀,?_⟩
  intro H Γ Δ l m lD lF mD mF
  let : DiscreteTopology l.group := lD
  let : IsCancelSMul l.group ℍ := lF
  let : DiscreteTopology m.group := mD
  let : IsCancelSMul m.group ℍ := mF
  intro o p r hr ho hp hObs
  obtain ⟨F⟩ := actual_native_lifts_ball_equiv_of_quotientBallAt_eq H Γ Δ l m o p r hObs
  exact Quot.sound (hLocal l.group m.group o p r hr ho hp F.isometry (fun _ => F.root) F.area.map_eq)

end WP.V5.Spectral.ActualFilledNormal
