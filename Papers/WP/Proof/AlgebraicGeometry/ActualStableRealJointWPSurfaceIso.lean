import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceTransport

/-! The marked algebraic groupoid acts by biholomorphisms, preserving the labelled points. -/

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

def marked (j : Fin n) : Surface hr C := ⟨C.prestable.marks j, C.prestable.section_eq j⟩

theorem transport_marked (j : Fin n) :
    transport hr a (marked hr j) = marked hr j := Surface.ext (a.marks j)

theorem transport_left (x : Surface hr C) :
    transport hr (Groupoid.inv a) (transport hr a x) = x := by
  apply Surface.ext
  change (x.point ≫ a.iso.hom) ≫ a.iso.inv = _
  rw [Category.assoc, a.iso.hom_inv_id, Category.comp_id]

theorem transport_right (x : Surface hr C') :
    transport hr a (transport hr (Groupoid.inv a) x) = x := by
  apply Surface.ext
  change (x.point ≫ a.iso.inv) ≫ a.iso.hom = _
  rw [Category.assoc, a.iso.inv_hom_id, Category.comp_id]

theorem transport_comp {C'' : StableMarkedCurveFamily G₀ g n} (b : C' ⟶ C'') (x : Surface hr C) :
    transport hr (a ≫ b) x = transport hr b (transport hr a x) :=
  Surface.ext (Category.assoc _ _ _).symm

variable [Smooth C.prestable.projection] [Smooth C'.prestable.projection]

def biholomorphism : Surface hr C ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Surface hr C' :=
  ⟨⟨transport hr a, transport hr (Groupoid.inv a), transport_left hr a, transport_right hr a⟩,
    transport_holomorphic hr a, transport_holomorphic hr (Groupoid.inv a)⟩

def punctured (C : StableMarkedCurveFamily G₀ g n) [Smooth C.prestable.projection] :
    TopologicalSpace.Opens (Surface hr C) :=
  ⟨(Set.range (marked hr (C := C)))ᶜ, (Set.finite_range _).isClosed.isOpen_compl⟩

theorem transport_punctured {x : Surface hr C} (hx : x ∈ punctured hr C) :
    transport hr a x ∈ punctured hr C' := by
  rintro ⟨j, hj⟩
  exact hx ⟨j, (biholomorphism hr a).injective ((transport_marked hr a j).trans hj)⟩

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
