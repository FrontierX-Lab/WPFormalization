import Papers.WP.Proof.Local.SurfaceRooting.SurfaceLaw
import Papers.WP.Proof.Local.TupleIntegral.PolishAndCap
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Topology
namespace WP.V5.Local.FrameRight
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

/-- The actual frame quotient retains its existing topological Borel sigma. -/
theorem frameBundle_t2 (Γ : SurfaceGroup) : T2Space (FrameBundle Γ) := by
  let : IsClosed (Γ.val.group : Set PSL2) := Γ.val.closedGroup.isClosed'
  change T2Space (MulAction.orbitRel.Quotient (Deck Γ) PSL2)
  infer_instance

theorem frameBundle_secondCountable (Γ : SurfaceGroup) :
    SecondCountableTopology (FrameBundle Γ) :=
  (MulAction.isOpenQuotientMap_quotientMk (Γ := Deck Γ) (T := PSL2)).secondCountableTopology

/-- Genuine right action on Γ\PSL2, without changing the source group. -/
def frameRight (Γ : SurfaceGroup) (h : PSL2) : FrameBundle Γ → FrameBundle Γ :=
  Quotient.map (fun x : PSL2 => x*h) (by
    intro x y hxy
    obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp hxy
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨a, ?_⟩
    change (a : PSL2)*(y*h)=x*h
    change (a : PSL2)*y=x at ha
    rw [←mul_assoc,ha])

@[simp] theorem frameRight_projection (Γ : SurfaceGroup) (h x : PSL2) :
    frameRight Γ h (frameProjection Γ x)=frameProjection Γ (x*h) := rfl

@[fun_prop] theorem continuous_frameRight (Γ : SurfaceGroup) (h : PSL2) :
    Continuous (frameRight Γ h) := by
  have hq : IsOpenQuotientMap (frameProjection Γ) := MulAction.isOpenQuotientMap_quotientMk
  apply hq.continuous_comp_iff.mp
  change Continuous (fun x : PSL2 => frameProjection Γ (x*h))
  exact (continuous_frameProjection Γ).comp (continuous_mul_const h)

@[fun_prop] theorem measurable_frameRight (Γ : SurfaceGroup) (h : PSL2) :
    Measurable (frameRight Γ h) := (continuous_frameRight Γ h).measurable

/-- The entire actual read surface descends, not just each finite configuration. -/
def readFrameSurface (Γ : SurfaceGroup) : FrameBundle Γ → SurfaceGroup :=
  Quotient.lift (reframedSurface Γ) (by
    intro h k hhk
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hhk
    exact reframedSurface_deck_mul Γ a k)

@[simp] theorem readFrameSurface_projection (Γ : SurfaceGroup) (x : PSL2) :
    readFrameSurface Γ (frameProjection Γ x)=reframedSurface Γ x := rfl

/-- Borel descent through the true countably separated quotient; no Quot.out
selector or alternate coinduced measurable space appears. -/
theorem measurable_readFrameSurface (Γ : SurfaceGroup) : Measurable (readFrameSurface Γ) := by
  let := frameBundle_t2 Γ
  let := frameBundle_secondCountable Γ
  apply (Measurable.measurable_comp_iff_of_surjective
    (continuous_frameProjection Γ).measurable (Quotient.mk_surjective)).mp
  change Measurable (fun x : PSL2 => reframedSurface Γ x)
  exact Measurable.of_uncurry_left
    (f := fun G : SurfaceGroup => fun x : PSL2 => reframedSurface G x)
    SurfaceRooting.measurable_reframedSurface (x := Γ)

/-- Moving a frame to the right reads the same actual conjugated subgroup. -/
theorem readFrameSurface_right (Γ : SurfaceGroup) (h : PSL2) (fr : FrameBundle Γ) :
    readFrameSurface Γ (frameRight Γ h fr)=reframedSurface (readFrameSurface Γ fr) h := by
  induction fr using Quotient.inductionOn with
  | h x =>
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    ext a
    change (x*h)*a*(x*h)⁻¹ ∈ Γ.val.group ↔ x*(h*a*h⁻¹)*x⁻¹ ∈ Γ.val.group
    group

end WP.V5.Local.FrameRight
