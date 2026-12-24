import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyUpper
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenNativeObstruction
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPrescribedCartierPoint

/-! Comparison of regular sections with analytic functions on a smooth compact curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "M" => Surface hr C
local notation "ev" => actualMarkedOpenEvaluation


def site (x : Surface hr C) := x.point (o)

omit [Smooth C.prestable.projection] in
theorem in_open {x : M} {U : (X).Opens} :
    site x ∈ U ↔ ⊤ ≤ x.point ⁻¹ᵁ U := by
  refine ⟨fun h y _ => ?_,fun h => h (show (o) ∈ (⊤ : (k₀).Opens) from trivial)⟩
  rw [Subsingleton.elim y (o)]
  exact h

omit [Smooth C.prestable.projection] in
theorem site_injective : Function.Injective (site (hr := hr) (C := C)) := by
  intro x y he
  obtain ⟨U,hU,hu,_⟩ := exists_isAffineOpen_mem_and_subset
    (x := site x) (U := ⊤) trivial
  obtain ⟨a,ha⟩ := lift_affine_open (s := x.point) hU hu
  obtain ⟨b,hb⟩ := lift_affine_open (s := y.point) hU (he ▸ hu : site y ∈ U)
  have h : a = b := by
    apply Disk.affine_eq (hU.fromSpec ≫ (q))
    · rw [← Category.assoc,ha,x.ground]
    · rw [← Category.assoc,hb,y.ground]
    apply hU.fromSpec.isOpenEmbedding.injective
    change (a ≫ hU.fromSpec) (o) = (b ≫ hU.fromSpec) (o)
    rwa [ha,hb]
  exact Surface.ext (ha.symm.trans ((congrArg (· ≫ hU.fromSpec) h).trans hb))

omit [Smooth C.prestable.projection] in
theorem site_closed (x : M) : IsClosed {site x} := by
  let _ := C.prestable.proper
  have hc := (isClosedImmersion_of_comp_eq_id (q) x.point x.ground).isClosedEmbedding
  convert hc.isClosed_range using 1
  ext y
  exact ⟨fun h => ⟨(o),h.symm⟩,fun ⟨a,ha⟩ =>
    ha.symm.trans (congrArg x.point (Subsingleton.elim _ _))⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
