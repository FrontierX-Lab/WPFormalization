import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskDevelopment

/-! Radial chart expansion is an isotopy on the open unit disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing


namespace DiskTurn

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] [T2Space M]
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
variable (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

variable {a : PSLAxis R.val} (s : CutSides a) (φ : ℂ → M) (hφ : _root_.Topology.IsOpenEmbedding φ)
variable (ρ : Circle ≃ₜ Circle)
variable (hr : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) =
    φ (ρ (circleParam u.val)))

open OpenPartialHomeomorph

def expand (v : I × ℂ) : ℂ :=
  (Real.sqrt (1 - ‖v.1.val • v.2‖ ^ 2))⁻¹ • v.2

theorem expand_mem (t : I) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    t.val • z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt (mem_ball_zero_iff.mp hz)

theorem expand_cont (v : I × ℂ) (h : v.2 ∈ ball (0 : ℂ) 1) : ContinuousAt expand v := by
  have ht := mem_ball_zero_iff.mp (expand_mem v.1 h)
  have hn : 0 < 1 - ‖v.1.val • v.2‖ ^ 2 := by nlinarith [norm_nonneg (v.1.val • v.2)]
  have h₀ : Continuous (fun w : I × ℂ => Real.sqrt (1 - ‖w.1.val • w.2‖ ^ 2)) :=
    Continuous.sqrt (continuous_const.sub
      (((continuous_subtype_val.comp continuous_fst).smul continuous_snd).norm.pow 2))
  exact (h₀.continuousAt.inv₀ (Real.sqrt_ne_zero'.mpr hn)).smul continuous_snd.continuousAt

theorem expand_inj (t : I) {x y : ℂ} (hx : x ∈ ball (0 : ℂ) 1)
    (hy : y ∈ ball (0 : ℂ) 1) (h : expand (t, x) = expand (t, y)) : x = y := by
  by_cases ht : t.val = 0
  · simpa [expand,ht] using h
  have hq (z : ℂ) : t.val • expand (t, z) = univUnitBall.symm (t.val • z) :=
    smul_comm _ _ _
  have he := congrArg (t.val • ·) h
  rw [hq,hq] at he
  exact (smul_right_injective ℂ ht)
    (univUnitBall.symm.injOn (expand_mem t hx) (expand_mem t hy) he)

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
