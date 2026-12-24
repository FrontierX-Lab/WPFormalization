import Papers.WP.Proof.Geometry.ActualFilledNormal.NativeFilledClassBorel
import Papers.WP.Proof.Geometry.ActualFilledNormal.FilledPolygonExact
import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.RerootGHP
import Papers.WP.Proof.Local.SamplingFamily.Dirichlet
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteWPAreaLaw.Conjugacy

/-! The closed filled metric-area class is observed at the literal old
area root. Its law is Borel and invariant under old PSL conjugacy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.BallBorel
open WP.V5.Local.SamplingFamily WP.V5.Stage1 WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving.Joint
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.QuotientConjugacyProof

local instance liftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance liftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

/-- The old physical point on the native quotient determines its genuine
filled marked class for any coherent lift. -/
def groupOldRootFilledClass (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (x : OrbitSurface Γ) : ProperGHP :=
  toProperGHP (groupPointed l.group (oldPoint l.group ((liftHomeomorph Γ l).symm x)))

@[simp] theorem groupOldRootFilledClass_projection (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (z : ℍ) :
    groupOldRootFilledClass Γ l (projection Γ z) = toProperGHP (groupFilledAt Γ l z) := by
  have h : (liftHomeomorph Γ l).symm (projection Γ z) =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z := by
    apply (liftHomeomorph Γ l).injective
    rw [Homeomorph.apply_symm_apply]
    exact (liftForward_projection Γ l z).symm
  simp only [groupOldRootFilledClass,h]
  rfl

theorem measurable_groupOldRootFilledClass (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    Measurable (groupOldRootFilledClass Γ l) := by
  let Y := groupFilledAt Γ l UpperHalfPlane.I
  let : MeasurableSpace (FilledPoint l.group) := borel _
  let : BorelSpace (FilledPoint l.group) := ⟨rfl⟩
  have h := measurable_reroot_toProperGHP Y
  exact h.comp ((continuous_oldPoint l.group).comp (liftHomeomorph Γ l).symm.continuous).measurable

theorem groupOldRootFilledClass_eq_of_native_old_class_eq (C : QuotientClassicalGeometry)
    (Γ Δ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (m : SL2Lift (Deck Δ))
    (x : OrbitSurface Γ) (y : OrbitSurface Δ)
    (h : toProperGHP (quotientPointedAt C Γ x) = toProperGHP (quotientPointedAt C Δ y)) :
    groupOldRootFilledClass Γ l x = groupOldRootFilledClass Δ m y := by
  obtain ⟨z,rfl⟩ := projection_surjective Γ x
  obtain ⟨w,rfl⟩ := projection_surjective Δ y
  rw [groupOldRootFilledClass_projection,groupOldRootFilledClass_projection]
  exact group_filled_class_eq_of_native_old_class_eq C Γ Δ l m z w h

private abbrev canonicalLift (Γ : SurfaceGroup) := CoherentLift.classicalLift (Deck Γ) Γ.property.2

/-- The true old-area-rooted filled class kernel on an actual deck group. -/
def groupOldRootFilledLaw (Γ : SurfaceGroup) : Measure ProperGHP :=
  (WP.V5.Local.Representation.areaRootLaw Γ).map (groupOldRootFilledClass Γ (canonicalLift Γ))

theorem measurable_groupOldRootFilledLaw (C : QuotientClassicalGeometry) :
    Measurable groupOldRootFilledLaw := by
  have hNorm := measurable_groupFilledAt_I_of_polygon_reverse (TopologicalSpace.denseSeq ℍ)
    (fun Γ a z y => groupCountablePolygonCost_le_intrinsicEDist Γ a _
      (TopologicalSpace.denseRange_denseSeq ℍ) z y)
  let f (p : SurfaceGroup × ℍ) := toProperGHP (groupFilledAt p.1 (canonicalLift p.1) p.2)
  have hf : Measurable f := measurable_groupFilledAt_of_normalized C hNorm Prod.fst measurable_fst
    (fun p => canonicalLift p.1) Prod.snd measurable_snd
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let E := f ⁻¹' s ∩ {p : SurfaceGroup × ℍ | p.2 ∈ dirichletDomain p.1}
  have hE : MeasurableSet E := (hf hs).inter measurableSet_dirichletDomain_joint
  have hInt := (measurable_const.indicator hE :
    Measurable (E.indicator (fun _ => (1 : ℝ≥0∞)))).lintegral_prod_right'
      (ν := (volume : Measure ℍ))
  convert measurable_areaMass.inv.mul hInt using 1
  funext Γ
  unfold groupOldRootFilledLaw WP.V5.Local.Representation.areaRootLaw
  have hRoot := measurable_groupOldRootFilledClass Γ (canonicalLift Γ)
  rw [Measure.map_smul _ hRoot.aemeasurable,Measure.smul_apply,smul_eq_mul,area,
    Measure.map_map hRoot (measurable_projection Γ),
    Measure.map_apply (hRoot.comp (measurable_projection Γ)) hs,
    Measure.restrict_apply (hRoot.comp (measurable_projection Γ) hs)]
  change (area Γ univ)⁻¹ * (volume : Measure ℍ)
      ((groupOldRootFilledClass Γ (canonicalLift Γ) ∘ projection Γ) ⁻¹' s ∩ dirichletDomain Γ) =
    (area Γ univ)⁻¹ * (∫⁻ z, E.indicator (fun _ => (1 : ℝ≥0∞)) (Γ,z) ∂(volume : Measure ℍ))
  congr 1
  calc
    _ = (volume : Measure ℍ) ((fun z => (Γ,z)) ⁻¹' E) := by
      congr 1
      ext z
      simp only [preimage_inter, mem_inter_iff, mem_preimage, Function.comp_apply, mem_setOf_eq, f, E,
        groupOldRootFilledClass_projection]
    _ = _ := by
      rw [← lintegral_indicator_one (measurable_prodMk_left hE)]
      rfl

/-- Genuine PSL conjugacy transports the same original old root and
therefore the same exact cusp-filled measured class. -/
theorem groupOldRootFilledLaw_conjugate (C : QuotientClassicalGeometry)
    (Γ Δ : SurfaceGroup) (a : PSL2)
    (ha : Γ.val.group.map (MulAut.conj a).toMonoidHom = Δ.val.group) :
    groupOldRootFilledLaw Γ = groupOldRootFilledLaw Δ := by
  let e := conjugatePointIsometry Γ Δ a ha (C.geometry Γ) (C.geometry Δ)
  have hArea : MeasurePreserving (e : OrbitSurface Γ → OrbitSurface Δ) (area Γ) (area Δ) :=
    conjugatePoint_measurePreserving Γ Δ a ha (C.geometry Γ) (C.geometry Δ)
  have hMass : area Γ univ = area Δ univ := by
    have he := congrArg (fun μ : Measure (OrbitSurface Δ) => μ univ) hArea.map_eq
    simpa only [Measure.map_apply hArea.measurable MeasurableSet.univ,preimage_univ] using he
  have hRoot : (WP.V5.Local.Representation.areaRootLaw Γ).map e =
      WP.V5.Local.Representation.areaRootLaw Δ := by
    rw [WP.V5.Local.Representation.areaRootLaw,WP.V5.Local.Representation.areaRootLaw,
      Measure.map_smul _ hArea.measurable.aemeasurable,hArea.map_eq,hMass]
  unfold groupOldRootFilledLaw
  rw [←hRoot,Measure.map_map (measurable_groupOldRootFilledClass Δ (canonicalLift Δ)) hArea.measurable]
  congr 1
  funext x
  exact groupOldRootFilledClass_eq_of_native_old_class_eq C Γ Δ _ _ x (e x)
    (Quot.sound ⟨e,rfl,hArea.map_eq⟩)

end WP.V5.Spectral.ActualFilledNormal
