import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraicMaps

/-! Exact recovery of marked algebraic arrows from algebraicity of holomorphic maps. -/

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

theorem analytify_injective :
    Function.Injective (fun t : C ⟶ C' => analytify hr t) := by
  intro a b h
  exact transport_faithful hr (fun x => congrArg (fun e : PointedEquiv hr C C' => e.val x) h)

theorem analytify_surjective (h : AlgebraicMaps hr) :
    Function.Surjective (fun t : C ⟶ C' => analytify hr t) := by
  rintro ⟨e, he⟩
  obtain ⟨u, hu, hf⟩ := h C C' e e.contMDiff
  obtain ⟨v, hv, hk⟩ := h C' C e.symm e.symm.contMDiff
  let w : C.prestable.curve ≅ C'.prestable.curve :=
    ⟨u, v, scheme_left hr hu hv hf hk e.symm_apply_apply,
      scheme_left hr hv hu hk hf e.apply_symm_apply⟩
  let a : C ⟶ C' := ⟨w, hu, fun j =>
    (hf (marked hr j)).trans (congrArg Surface.point (he j))⟩
  refine ⟨a, ?_⟩
  apply Subtype.ext
  ext x : 1
  exact Surface.ext (hf x)

def pointedEquiv (h : AlgebraicMaps hr) : (C ⟶ C') ≃ PointedEquiv hr C C' :=
  Equiv.ofBijective (fun t : C ⟶ C' => analytify hr t)
    ⟨analytify_injective hr, analytify_surjective hr h⟩

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
