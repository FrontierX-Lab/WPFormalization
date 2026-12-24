import Papers.WP.Proof.Local.BorderedSource.ReferenceCuspCoordinates
import Papers.WP.Proof.Local.CuspLabels.Peripheral

/-! The physical bordered cut uses the original peripheral labels
on the actual cut component stabilizers of the SAME marked surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry (SimpleTrace)
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Spectral
open WP.V5.Local.CuspLabels WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding
open WP.V5.Local.FN (PeripheralSystem)

universe u v

/-- Each component of an actual simple bordered waist has the complete
peripheral system induced by its original labelled cusps. Its generators
are conjugated original holonomies in the true component stabilizer. -/
theorem actual_bordered_simple_waist_component_peripherals
    {R : CofiniteSurfaceGroup} {k b : ℕ} {P : PeripheralSystem R.val (k+b)}
    {x : Fin b → ℝ} (hx : ∀ i, 0 < x i)
    (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k x))
    {B : BorderedGeometry.{u,v}} (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))
    (γ : B.curves.Primitive) (hs : SimpleTrace B γ) :
    let Γ := BorderedWP.markedImage ρ
    let a := C.markedAxisEquiv.symm (B.curves.representative γ)
    let cut : Fin 1 → PSLAxis Γ := fun _ => a
    let P₀ := markedCuspPeripherals hx ρ
    ∀ c : Vertex Γ cut,
      ∃ Q : PeripheralSystem (subgroupSurface Γ (componentStabilizer Γ cut c))
          (cuspCount Γ cut P₀ c),
        ∀ i, ∃ g : Deck Γ,
          (Q.generator i : PSL2) =
            (g : PSL2) * (P₀.generator (cuspIndex Γ cut P₀ c i).val : PSL2) * (g : PSL2)⁻¹ := by
  let Γ := BorderedWP.markedImage ρ
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  have hClass : B.curves.classOf (C.markedAxisEquiv a) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  have hLength := (C.marked_axis_class_length_trace B.curves a).1
  rw [hClass] at hLength
  have hNative : InjOn (markedAxisCorePoint a) (Ico 0 (B.curves.length γ)) :=
    (CoreCoordinateRealization.native_simple_iff_marked B C γ).mp hs
  rw [hLength] at hNative
  have hCut : IsSimpleCut Γ cut := by
    refine ⟨?_,fun i j h => False.elim (h (Subsingleton.elim i j))⟩
    intro _ s hst t htt hEq
    exact hNative hst htt (Subtype.ext hEq)
  exact exists_component_peripheral Γ cut hCut (markedCuspPeripherals hx ρ)

end WP.V5.Local.BorderedSource
