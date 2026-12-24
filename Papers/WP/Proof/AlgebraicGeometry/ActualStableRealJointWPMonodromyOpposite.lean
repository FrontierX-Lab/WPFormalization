import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyOrigin
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyCircle

/-! The two opposite images of a free orbit determine a regular lift in PSL. -/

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


theorem fixed_lift {A : E → SL₂} (ha : ∀ y, A y • i₀ = i₀) {q : E → ℍ}
    (hq : ContDiffAt ℝ 1 (fun y => cayley (q y)) x) (hn : cayley (q x) ≠ 0)
    (hp : ContDiffAt ℝ 1 (fun y => cayley (A y • q y)) x) :
    Liftable (fun y => proj (A y)) x := by
  have ht : ContDiffAt ℝ 1 (fun y => fixedRoot (A y) ^ 2) x := by
    apply (hp.mul (hq.inv hn)).congr_of_eventuallyEq
    filter_upwards [hq.continuousAt.eventually_ne hn] with y hy
    rw [fixed_phase (ha y), Pi.inv_apply, ← div_eq_mul_inv, mul_div_cancel_right₀ _ hy]
  obtain ⟨g, hg, hu⟩ := unit_root ht (Eventually.of_forall fun y => by
    rw [norm_pow, fixed_unit (ha y), one_pow])
  refine ⟨_, circle_entries hg (hu.mono fun _ h => h.1), ?_⟩
  filter_upwards [hu] with y hy
  exact circle_agree (ha y) hy.1 hy.2

theorem opposite_lift {A : E → SL₂}
    (hf : ContDiffAt ℝ 1 (fun y => cayley (A y • i₀)) x)
    (hb : ContDiffAt ℝ 1 (fun y => cayley ((A y)⁻¹ • i₀)) x)
    (hn : cayley ((A x)⁻¹ • i₀) ≠ 0) : Liftable (fun y => proj (A y)) x := by
  let T := fun y => (A y • i₀).toSL2R
  let R := fun y => (T y)⁻¹ * A y
  have ht : Entries T x := point_entries hf
  have hr (y) : R y • i₀ = i₀ := by
    unfold R
    rw [mul_smul]
    exact (inv_smul_eq_iff.mpr (UpperHalfPlane.toSL2R_smul_I _).symm)
  have hp : ContDiffAt ℝ 1 (fun y => cayley (R y • ((A y)⁻¹ • i₀))) x := by
    apply (entries_origin ht.inv).congr_of_eventuallyEq
    filter_upwards with y
    simp only [R, mul_smul, smul_inv_smul]
  have h := fixed_lift hr hb hn hp
  have hT : Liftable (fun y => proj (T y)) x :=
    ⟨T, ht, Eventually.of_forall fun _ => rfl⟩
  apply (hT.mul h).congr
  filter_upwards with y
  rw [← map_mul]
  simp [R]

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
