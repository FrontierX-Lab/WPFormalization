import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyOpposite

/-! Read the marked representation directly from its two-sided orbit, without traces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff UpperHalfPlane MatrixGroups ComplexConjugate
open scoped Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof
open WP.Analysis.PlanarRegularity

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}


theorem lift_orbit {f : E → PSL2}
    (hf : ContDiffAt ℝ 1 (fun y => cayley (f y • i₀)) x)
    (hb : ContDiffAt ℝ 1 (fun y => cayley ((f y)⁻¹ • i₀)) x)
    (hn : cayley ((f x)⁻¹ • i₀) ≠ 0) : Liftable f x := by
  choose A hA using fun y => QuotientGroup.mk_surjective (f y)
  have he : f = fun y => proj (A y) := funext fun y => (hA y).symm
  rw [he] at hf hb hn ⊢
  simp only [← map_inv] at hb hn
  exact opposite_lift hf hb hn

variable {G : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem G.val n}
    {L : Fin n → ℝ} {f : E → BorderedWP.MarkedRepresentation P L}

theorem regular_of_orbit
    (h : ∀ a : Deck G.val, a ≠ 1 →
      ContDiffAt ℝ 1 (fun y => cayley ((f y).val.hom a • i₀)) x ∧
        cayley ((f x).val.hom a • i₀) ≠ 0) : Holonomy.Regular f x := by
  intro a
  by_cases ha : a = 1
  · subst a
    simp only [map_one]
    exact Liftable.const 1
  have hb := h a⁻¹ (inv_ne_one.mpr ha)
  simp only [map_inv] at hb
  exact lift_orbit (h a ha).1 hb.1 hb.2

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
