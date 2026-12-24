import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceImage
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalModuli

/-! The uniformization obstruction is precisely comparison with the algebraic genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.V5.Local.WPSource WP.Topology.StandardOrientable

variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)
    [Smooth C.prestable.projection]

theorem marked_uniformization_iff :
    (∃ r : MarkedRepresentation (actualWPPeripheral g n hr) 0, UniformizedBy hr C r) ↔
      singularEuler (Surface hr C) = (2 : ℤ) - 2 * g := by
  constructor
  · rintro ⟨r, K, _⟩
    exact (singularEuler_homeomorph K.toHomeomorph).trans
      ((image_euler r).trans (reference_euler _ (actualWPPants g n hr)))
  intro he
  let _ := connected hr C
  obtain ⟨V⟩ := (model_iff hr C g).mpr he
  have hm : Function.Injective (Surface.marked hr (C := C)) := by
    intro a b h
    by_contra hn
    have he : C.prestable.marks a = C.prestable.marks b := congrArg Surface.point h
    have hd := C.prestable.disjoint hn
    change Disjoint (Set.range (C.prestable.marks a)) (Set.range (C.prestable.marks b)) at hd
    rw [he] at hd
    obtain ⟨p, hp⟩ := Set.range_nonempty (C.prestable.marks b)
    exact Set.disjoint_left.mp hd hp hp
  exact model_uniformization _ (actualWPPants g n hr) hr V _ hm

theorem uniformizes_iff_euler :
    UniformizesCurves hr ↔
      ∀ (Y : Physical.Object g n) [Smooth Y.prestable.projection],
        singularEuler (Surface hr Y) = (2 : ℤ) - 2 * g :=
  ⟨fun h Y _ => (marked_uniformization_iff hr Y).mp (h Y),
    fun h Y _ => (marked_uniformization_iff hr Y).mpr (h Y)⟩

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
