import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMarkedModuli
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! A marked algebraic isomorphism is detected by its action on the complex points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface

open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

/-- Equality on complex points detects arrows even for nodal curves. -/
theorem transport_ext (hr : 2 < 2 * g + n) {C C' : StableMarkedCurveFamily G₀ g n}
    {a b : C ⟶ C'} (h : ∀ x, transport hr a x = transport hr b x) : a = b := by
  let _ : Flat C.prestable.projection := C.prestable.flat
  let _ : GeometricallyReduced C.prestable.projection := C.prestable.reduced
  let _ : IsReduced C.prestable.curve :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian C.prestable.projection
  let _ : IsProper C.prestable.projection := C.prestable.proper
  let _ : IsProper C'.prestable.projection := C'.prestable.proper
  let _ : LocallyOfFiniteType (a.iso.hom ≫ C'.prestable.projection) := by
    rw [a.hom_over]
    infer_instance
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  refine AlgebraicGeometry.ext_of_apply_eq C'.prestable.projection Set.univ
    isOpen_univ.isLocallyClosed dense_univ ?_ (a.hom_over.trans b.hom_over.symm)
  intro x _ hx
  let p := pointOfClosedPoint C.prestable.projection x hx
  have he : p ≫ a.iso.hom = p ≫ b.iso.hom :=
    congrArg Surface.point (h ⟨p, pointOfClosedPoint_comp _ _ _⟩)
  let z := IsLocalRing.closedPoint ℂ
  have hz := congrArg (fun f : G₀ ⟶ C'.prestable.curve => f z) he
  change a.iso.hom (p z) = b.iso.hom (p z) at hz
  rwa [show p z = x from pointOfClosedPoint_apply _ _ _ _] at hz

/-- The analytic transport of smooth marked curves is faithful. -/
theorem transport_faithful (hr : 2 < 2 * g + n) {C C' : StableMarkedCurveFamily G₀ g n}
    [Smooth C.prestable.projection] [Smooth C'.prestable.projection]
    {a b : C ⟶ C'} (h : ∀ x, transport hr a x = transport hr b x) : a = b :=
  transport_ext hr h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface
