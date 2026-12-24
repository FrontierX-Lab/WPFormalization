import Papers.WP.Proof.Local.WeilPetersson.ActualBorelOriginalCuspSource
import Papers.WP.Proof.Geometry.ActualCompleteBorderedMatrixLift
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

/-! The existing complete hyperbolic source factory applied to the original
labelled cusp lift has exactly the represented PSL deck group. Its source
area and measurable group readout are the same ones used by the actual WP
quotient, with no choice of an alternate subgroup. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.WPSource

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicModel.CompleteFiniteType WP.V5.Spectral.ActualCuspCountProof

variable {n : ℕ} (Γ : CofiniteSurfaceGroup) (C : LabelledCuspGeometry Γ.val n)

private theorem actual_cofinite_cusp_lift_finite_area :
    letI : DiscreteTopology C.lift.group := C.discrete
    letI : IsCancelSMul C.lift.group ℍ := C.free
    WP.Geometry.HyperbolicModel.OrbitSurface.area C.lift.group univ ≠ ⊤ := by
  have h := (liftForward_measurePreserving Γ.val C.lift).measure_preimage
    MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at h
  exact h.trans_ne Γ.property.2

/-- Original complete bordered data uses the whole native quotient of the
very same labelled cusp lift. -/
def actualCofiniteQuotientSource : BorderedGeometry.{0, 0} :=
  @completeBorderedGeometry C.lift.group C.discrete C.free
    (actual_cofinite_cusp_lift_finite_area Γ C)

local notation "B" => actualCofiniteQuotientSource Γ C

@[simp] theorem actualCofiniteQuotientSource_domain : (B).surface.domain = univ := rfl

@[simp] theorem actualCofiniteQuotientSource_boundaries : (B).boundaries = 0 := by
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  exact completeBorderedGeometry_boundaries_zero _ _

@[simp] theorem actualCofiniteQuotientSource_cusps : (B).cusps = n := by
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  exact actual_cuspClass_card Γ.val C.lift C.peripheral

private def actualCofiniteQuotientSource_lift : SL2Lift (sourceDeck (B).surface) :=
  @completeBorderedGeometry_originalMatrixLift C.lift.group C.free C.discrete
    (actual_cofinite_cusp_lift_finite_area Γ C)

@[simp] theorem actualCofiniteQuotientSource_deck : sourceDeck (B).surface = Deck Γ.val := by
  let l := actualCofiniteQuotientSource_lift Γ C
  have he (a : C.lift.group) : (l.equivalence a : PSL2) = (C.lift.equivalence a : PSL2) :=
    (l.projects a).symm.trans (C.lift.projects a)
  ext x
  constructor
  · intro h
    let a := l.equivalence.symm ⟨x,h⟩
    have hEq : (C.lift.equivalence a : PSL2) = x :=
      (he a).symm.trans (congrArg Subtype.val (l.equivalence.apply_symm_apply ⟨x,h⟩))
    exact hEq ▸ (C.lift.equivalence a).property
  · intro h
    let a := C.lift.equivalence.symm ⟨x,h⟩
    have hEq : (l.equivalence a : PSL2) = x :=
      (he a).trans (congrArg Subtype.val (C.lift.equivalence.apply_symm_apply ⟨x,h⟩))
    exact hEq ▸ (l.equivalence a).property

theorem actualCofiniteQuotientSource_regularity : DeckRegularity (B).surface := by
  constructor
  · rw [actualCofiniteQuotientSource_deck Γ C]
    exact Γ.val.property.1
  · rw [actualCofiniteQuotientSource_deck Γ C]
    exact Γ.val.property.2

/-- The canonical original-source deck readout literally equals the
represented surface group, independently of its regularity proof. -/
theorem actualCofiniteQuotientSource_group (h : DeckRegularity (B).surface) :
    sourceGroup (B).surface h = Γ.val := by
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  apply ClosedSubgroup.ext
  exact congrArg SetLike.coe (actualCofiniteQuotientSource_deck Γ C)

/-- The same labelled cusp atlas, read on the canonical original-source group. -/
def actualCofiniteQuotientSource_groupCusps (h : DeckRegularity (B).surface) :
    LabelledCuspGeometry (sourceGroup (B).surface h) n :=
  (actualCofiniteQuotientSource_group Γ C h).symm ▸ C

variable {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}

/-- The exact same-source condition persists after taking the canonical
deck presentation of the actual complete quotient. -/
theorem actualCofiniteQuotientSource_sameLabelledSource
    (h : DeckRegularity (B).surface) (ρ : FN.MarkedRepresentation P)
    (hρ : IsSameLabelledSource P ρ Γ.val C.peripheral) :
    IsSameLabelledSource P ρ (sourceGroup (B).surface h)
      (actualCofiniteQuotientSource_groupCusps Γ C h).peripheral := by
  have hTransport {Δ : SurfaceGroup} (he : Δ = Γ.val) :
      IsSameLabelledSource P ρ Δ ((he.symm ▸ C : LabelledCuspGeometry Δ n)).peripheral := by
    subst Δ
    exact hρ
  exact hTransport (actualCofiniteQuotientSource_group Γ C h)

/-- The area of the selected native source is the actual Poincaré area
of the same original quotient, compared by the canonical point isometry. -/
theorem actualCofiniteQuotientSource_areaCompatibility (h : DeckRegularity (B).surface) :
    SourceAreaCompatibility (B).surface rfl h
      (quotientGeometrySpecification (sourceGroup (B).surface h)) :=
  sourceAreaCompatibility_of_lift (B).surface rfl h (actualCofiniteQuotientSource_lift Γ C)

variable {X : Type*} [MeasurableSpace X]

/-- A measurable original holonomy family gives precisely the measurable
source-group field needed by the ordinary complete-source realization. -/
theorem measurable_actualCofiniteQuotientSource_group
    (s : X → FN.MarkedRepresentation P) (hs : Measurable s)
    (C : ∀ x, LabelledCuspGeometry (FN.markedImage (s x)) n) :
    let Γ (x : X) : CofiniteSurfaceGroup := ⟨FN.markedImage (s x), (s x).property.cofinite⟩
    let S (x : X) := (actualCofiniteQuotientSource (Γ x) (C x)).surface
    Measurable (fun x => (sourceGroup (S x) (actualCofiniteQuotientSource_regularity
      (Γ x) (C x))).val) := by
  dsimp only
  have hMeas := (measurable_actual_marked_image_state P).comp hs
  convert hMeas using 1
  funext x
  let Γ : CofiniteSurfaceGroup := ⟨FN.markedImage (s x), (s x).property.cofinite⟩
  exact congrArg (fun d : SurfaceGroup => d.val) (actualCofiniteQuotientSource_group Γ (C x)
    (actualCofiniteQuotientSource_regularity Γ (C x)))

end WP.V5.Local.WPSource
