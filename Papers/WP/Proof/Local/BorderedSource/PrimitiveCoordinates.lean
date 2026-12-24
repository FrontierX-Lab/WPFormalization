import Papers.WP.Proof.Local.BorderedSource.CoreCoordinates
import Papers.WP.Proof.Local.Joint.PrimitiveAxes
import Papers.WP.Proof.External.ShortFillingGeometry

/-! Exact primitive coordinates on the same closed convex core of a
bordered WP surface. A marked axis lands inside that core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set
open scoped UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover

universe u v
variable {S : QuotientSurface.{u}} {Γ : SurfaceGroup} (C : CoreCoordinateRealization S Γ)

private def coordinateDeckEquiv : Deck Γ ≃* S.Γ :=
  ((Γ.val.group.equivMapOfInjective (MulAut.conj C.coordinate).toMonoidHom
    (MulAut.conj C.coordinate).injective).trans
      ((Γ.val.group.map (MulAut.conj C.coordinate).toMonoidHom).equivMapOfInjective
        pslToIsometryHom pslToIsometryHom_injective)).trans (MulEquiv.subgroupCongr C.group_eq.symm)

private theorem coordinateDeckEquiv_apply (a : Deck Γ) (z : ℍ) :
    (coordinateDeckEquiv C a).val (C.coordinate • z) = C.coordinate • ((a : PSL2) • z) := by
  change ((C.coordinate * (a : PSL2) * C.coordinate⁻¹) • (C.coordinate • z)) = _
  simp only [mul_smul,inv_smul_smul]

private theorem marked_axis_in_core (a : PSLAxis Γ) (t : ℝ) : a.axis t ∈ coreDomain Γ.val.group := by
  have ha : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  apply axisSet_subset_core Γ.val.group (a.deck : PSL2) a.deck.property ha
  rw [axisSet_eq_range (a.deck : PSL2) a.axis a.isometry a.period a.period_pos a.translates]
  exact mem_range_self t

private def axisFromMarking (a : PSLAxis Γ) : PrimitiveAxis S.Γ S.domain where
  deck := coordinateDeckEquiv C a.deck
  axis := fun t => C.coordinate • a.axis t
  isometry := (pslToIsometryHom C.coordinate).isometry.comp a.isometry
  period := a.period
  period_pos := a.period_pos
  translates t := (coordinateDeckEquiv_apply C a.deck (a.axis t)).trans
    (congrArg (fun z : ℍ => C.coordinate • z) (a.translates t))
  in_domain t := C.domain_eq.symm ▸ mem_image_of_mem _ (marked_axis_in_core a t)
  primitive b m hm h := by
    apply a.primitive ((coordinateDeckEquiv C).symm b) m hm
    simpa only [map_pow,MulEquiv.symm_apply_apply] using congrArg (coordinateDeckEquiv C).symm h

private def axisToMarking (a : PrimitiveAxis S.Γ S.domain) : PSLAxis Γ where
  deck := (coordinateDeckEquiv C).symm a.deck
  axis := fun t => C.coordinate⁻¹ • a.axis t
  isometry := (pslToIsometryHom C.coordinate⁻¹).isometry.comp a.isometry
  period := a.period
  period_pos := a.period_pos
  translates t := by
    have h := coordinateDeckEquiv_apply C ((coordinateDeckEquiv C).symm a.deck) (C.coordinate⁻¹ • a.axis t)
    rw [MulEquiv.apply_symm_apply,smul_inv_smul,a.translates] at h
    apply MulAction.injective C.coordinate
    change C.coordinate • (((coordinateDeckEquiv C).symm a.deck : PSL2) •
      (C.coordinate⁻¹ • a.axis t)) =
        C.coordinate • (C.coordinate⁻¹ • a.axis (t + a.period))
    rw [smul_inv_smul]
    exact h.symm
  primitive b m hm h := by
    apply a.primitive (coordinateDeckEquiv C b) m hm
    simpa only [map_pow,MulEquiv.apply_symm_apply] using congrArg (coordinateDeckEquiv C) h

/-- Complete marked axial coordinates on the original bordered quotient,
with the same primitive period and no need to close its geodesic boundary. -/
def CoreCoordinateRealization.markedAxisEquiv : PSLAxis Γ ≃ PrimitiveAxis S.Γ S.domain where
  toFun := axisFromMarking C
  invFun := axisToMarking C
  left_inv a := by
    cases a
    simp only [axisFromMarking,axisToMarking,MulEquiv.symm_apply_apply,inv_smul_smul]
  right_inv a := by
    cases a
    simp only [axisFromMarking,axisToMarking,MulEquiv.apply_symm_apply,smul_inv_smul]

/-- The complete marked class readout preserves the actual unoriented
primitive conjugacy relation. -/
theorem CoreCoordinateRealization.marked_axis_class_eq_iff (D : PrimitiveGeometry.{u,v} S)
    (a b : PSLAxis Γ) :
    D.classOf (C.markedAxisEquiv a) = D.classOf (C.markedAxisEquiv b) ↔
      pslConjugateOrInverse a.deck b.deck := by
  rw [D.class_eq_iff]
  change conjugateOrInverse (coordinateDeckEquiv C a.deck) (coordinateDeckEquiv C b.deck) ↔ _
  constructor
  · rintro ⟨g,h | h⟩
    · exact ⟨(coordinateDeckEquiv C).symm g,Or.inl (by
        simpa only [map_mul,map_inv,MulEquiv.symm_apply_apply] using congrArg (coordinateDeckEquiv C).symm h)⟩
    · exact ⟨(coordinateDeckEquiv C).symm g,Or.inr (by
        simpa only [map_mul,map_inv,MulEquiv.symm_apply_apply] using congrArg (coordinateDeckEquiv C).symm h)⟩
  · rintro ⟨g,h | h⟩
    · exact ⟨coordinateDeckEquiv C g,Or.inl (by
        simpa only [map_mul,map_inv] using congrArg (coordinateDeckEquiv C) h)⟩
    · exact ⟨coordinateDeckEquiv C g,Or.inr (by
        simpa only [map_mul,map_inv] using congrArg (coordinateDeckEquiv C) h)⟩

/-- The physical class is exhaustive on the native bordered catalogue. -/
theorem CoreCoordinateRealization.marked_axis_class_surjective (D : PrimitiveGeometry.{u,v} S) :
    Function.Surjective (D.classOf ∘ C.markedAxisEquiv) := by
  intro γ
  refine ⟨C.markedAxisEquiv.symm (D.representative γ),?_⟩
  exact (congrArg D.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans (D.class_representative γ)

/-- The projected axis lives in the actual full measure core. -/
def markedAxisCorePoint (a : PSLAxis Γ) (t : ℝ) : CorePoint Γ :=
  ⟨projection Γ (a.axis t),⟨a.axis t,marked_axis_in_core a t,rfl⟩⟩

/-- Both physical length and the full pointwise trace use the same marking. -/
theorem CoreCoordinateRealization.marked_axis_class_length_trace (D : PrimitiveGeometry.{u,v} S)
    (a : PSLAxis Γ) :
    D.length (D.classOf (C.markedAxisEquiv a)) = a.period ∧
    D.trace (D.classOf (C.markedAxisEquiv a)) = C.point '' range (markedAxisCorePoint a) := by
  refine ⟨D.period_class (C.markedAxisEquiv a),?_⟩
  unfold PrimitiveGeometry.trace
  rw [D.trace_class]
  have h : S.project ∘ (C.markedAxisEquiv a).axis = C.point ∘ markedAxisCorePoint a :=
    funext fun t => (C.point_projection (a.axis t) (marked_axis_in_core a t)).symm
  simpa only [range_comp] using congrArg range h

/-- Simplicity of the original primitive is tested on its own marked core
trace at its physical period. -/
theorem CoreCoordinateRealization.native_simple_iff_marked (B : BorderedGeometry.{u,v})
    (D : CoreCoordinateRealization B.surface Γ) (γ : B.curves.Primitive) :
    SimpleTrace B γ ↔ InjOn
      (markedAxisCorePoint (D.markedAxisEquiv.symm (B.curves.representative γ)))
      (Ico 0 (B.curves.length γ)) := by
  let a := D.markedAxisEquiv.symm (B.curves.representative γ)
  have hEq (t : ℝ) : D.point (markedAxisCorePoint a t) = curveParam B γ t := by
    rw [curveParam]
    have h := D.point_projection (a.axis t) (marked_axis_in_core a t)
    change D.point (markedAxisCorePoint a t) = B.surface.project ((D.markedAxisEquiv a).axis t) at h
    rwa [D.markedAxisEquiv.apply_symm_apply (B.curves.representative γ)] at h
  constructor
  · intro hs t ht w hw h
    exact hs ht hw ((hEq t).symm.trans ((congrArg D.point h).trans (hEq w)))
  · intro hs t ht w hw h
    apply hs ht hw
    apply D.point.injective
    exact (hEq t).trans (h.trans (hEq w).symm)

end WP.V5.Local.BorderedSource
