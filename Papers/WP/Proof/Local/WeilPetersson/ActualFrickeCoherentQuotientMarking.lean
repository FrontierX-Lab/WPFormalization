import Papers.WP.Proof.Local.BorderedWP.Representations
import Papers.WP.Proof.Local.BorderedSource.OriginalPSLQuotientMaps

/-! Descend the actual geometric marking of a mixed representation to
the original coherent quotients for arbitrary choices of both lifts. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.External.HyperbolicPacking
open WP.V5.Local.Representation WP.V5.Local.FN
open WP.Geometry.HyperbolicModel

namespace WP.V5.Local.WeilPetersson

open WP.V5.Local.BorderedSource (exists_original_PSL_quotient_homeomorph_of_equivariant)
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)

/-- The original reference and mixed-image native quotients have an
actual homeomorphism associated with the given geometric marking. -/
theorem exists_coherent_quotient_homeomorph_from_mixed_marking
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P L)
    (m : SL2Lift (Deck R.val)) (l : SL2Lift (Deck (BorderedWP.markedImage ρ))) :
    Nonempty (OrbitSurface m.group ≃ₜ OrbitSurface l.group) := by
  obtain ⟨H,_,h⟩ := ρ.property.marking
  let η : Deck R.val ≃* Deck (BorderedWP.markedImage ρ) :=
    MulEquiv.ofBijective ρ.val.hom.rangeRestrict
      ⟨fun _ _ he => ρ.property.faithful (congrArg Subtype.val he),
        ρ.val.hom.rangeRestrict_surjective⟩
  obtain ⟨q,_⟩ := exists_original_PSL_quotient_homeomorph_of_equivariant R.val
    (BorderedWP.markedImage ρ) H η (fun a z => h a z)
  exact ⟨(liftHomeomorph R.val m).trans (q.trans (liftHomeomorph (BorderedWP.markedImage ρ) l).symm)⟩

end WP.V5.Local.WeilPetersson
