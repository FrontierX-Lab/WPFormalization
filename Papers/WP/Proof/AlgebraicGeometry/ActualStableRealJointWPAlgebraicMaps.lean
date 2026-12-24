import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAnalyticArrows
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPTransportFaithful

/-! Only algebraization on points is needed to recover the two inverse identities. -/

noncomputable section
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface

variable {C} {C' : StableMarkedCurveFamily G₀ g n} (a : C ⟶ C')


open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods.Filling
variable [Smooth C.prestable.projection] [Smooth C'.prestable.projection]
local notation "P₁" => actualWPPeripheral g n hr
variable (ρ σ : MarkedRepresentation (actualWPPeripheral g n hr) 0)

def AlgebraicMaps : Prop :=
  ∀ (Y Z : Physical.Object g n) [Smooth Y.prestable.projection] [Smooth Z.prestable.projection]
    (f : Surface hr Y → Surface hr Z), ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f →
      ∃ a : Y.prestable.curve ⟶ Z.prestable.curve,
        a ≫ Z.prestable.projection = Y.prestable.projection ∧
          ∀ x, x.point ≫ a = (f x).point

omit [Smooth C.prestable.projection] [Smooth C'.prestable.projection] in
theorem scheme_left {u : C.prestable.curve ⟶ C'.prestable.curve}
    {v : C'.prestable.curve ⟶ C.prestable.curve}
    (hu : u ≫ C'.prestable.projection = C.prestable.projection)
    (hv : v ≫ C.prestable.projection = C'.prestable.projection)
    {f : Surface hr C → Surface hr C'} {k : Surface hr C' → Surface hr C}
    (hf : ∀ x, x.point ≫ u = (f x).point) (hk : ∀ x, x.point ≫ v = (k x).point)
    (hl : Function.LeftInverse k f) : u ≫ v = 𝟙 _ := by
  let _ : Flat C.prestable.projection := C.prestable.flat
  let _ : GeometricallyReduced C.prestable.projection := C.prestable.reduced
  let _ : IsReduced C.prestable.curve :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian C.prestable.projection
  let _ : IsProper C.prestable.projection := C.prestable.proper
  have h : (u ≫ v) ≫ C.prestable.projection = C.prestable.projection := by
    rw [Category.assoc, hv, hu]
  let _ : LocallyOfFiniteType ((u ≫ v) ≫ C.prestable.projection) := by
    rw [h]
    infer_instance
  refine AlgebraicGeometry.ext_of_apply_eq C.prestable.projection Set.univ
    isOpen_univ.isLocallyClosed dense_univ ?_ (by rw [h, Category.id_comp])
  intro x _ hx
  let p := pointOfClosedPoint C.prestable.projection x hx
  let y : Surface hr C := ⟨p, pointOfClosedPoint_comp _ _ _⟩
  have he : y.point ≫ (u ≫ v) = y.point ≫ 𝟙 _ := by
    rw [← Category.assoc, hf, hk, hl y, Category.comp_id]
  let z := IsLocalRing.closedPoint ℂ
  have hz := congrArg (fun f : G₀ ⟶ C.prestable.curve => f z) he
  change (u ≫ v) (p z) = (𝟙 C.prestable.curve) (p z) at hz
  rwa [show p z = x from pointOfClosedPoint_apply _ _ _ _] at hz

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
