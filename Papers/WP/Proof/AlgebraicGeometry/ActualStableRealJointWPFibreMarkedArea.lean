import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreMarkedJet

/-! The forgotten point lies in the ordinary hyperbolic locus of the retained curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface


def retainedCurve (hr : 2 < 2 * g + n) (F : StableMarkedCurveFamily K₀ g (n + 1))
    [Smooth F.prestable.projection] : StableMarkedCurveFamily K₀ g n :=
  kept F 0 (free_mark hr F)

instance retained_smooth : Smooth (retainedCurve hr F).prestable.projection :=
  ‹Smooth F.prestable.projection›

theorem free_position (i : Fin n) :
    F.prestable.marks 0 ≠ (retainedCurve hr F).prestable.marks i := by
  intro h
  exact (Fin.succ_ne_zero i) (Orders.marks_injective (C := F) h.symm)
namespace AtMark

variable (A : AtMark F) (B : AtMark G) (e : F ≅ G)
    (x : Retained.Chart F 0) (y : Retained.Chart G 0)
    (l : y.U.val ≤ e.inv.iso.hom ⁻¹ᵁ x.U.val) (u : y.valuesˣ)
    (hu : e.inv.iso.hom.appLE _ _ l x.t = y.t * (u : y.values))

local notation "t₀" => A.D.transfer (B.D.along e.inv)


variable (U V : UniformizesCurves hr)

def logArea := hyperbolicLog hr U (C := retainedCurve hr F) A.D 0

set_option maxHeartbeats 600000 in
-- Compare the two coefficient readings after dropping precisely the new label.
theorem area_compare :
    Real.exp (A.logArea hr U) = Real.exp (B.logArea hr V) * Complex.normSq (deriv t₀ 0) := by
  let b : retainedCurve hr G ⟶ retainedCurve hr F :=
    oldHom 0 (free_mark hr F) (free_mark hr G) e.inv
  have ho (i : Fin n) : B.D.point (t₀ 0) ≠ (retainedCurve hr G).prestable.marks i := by
    rw [(A.moves_center B e).2, B.center]
    exact free_position hr (F := G) i
  have hc := hyperbolic_change hr U V (C := retainedCurve hr F)
    (C' := retainedCurve hr G) A.D B.D b (A.moves_center B e).1 ho
  change Real.exp (A.logArea hr U) = Real.exp
    (hyperbolicLog hr V (C := retainedCurve hr G) B.D (t₀ 0)) * _ at hc
  rw [(A.moves_center B e).2] at hc
  exact hc

end AtMark

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
