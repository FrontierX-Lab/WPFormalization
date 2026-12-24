import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkImage

/-! A continuous global family equal to the prescribed small translation near zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy.DiskTurn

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

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "Word" => Deck R.val

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
local notation "Raw" => MarkedRepresentation P 0



theorem global_bump {a : ℂ} (χ : ContDiffBump a) :
    ∃ (e : ℂ → ℂ ≃ₜ ℂ) (d : ℂ → ℂ), d =ᶠ[𝓝 0] id ∧
      Continuous (fun q : ℂ × ℂ => e q.1 q.2) ∧ ∀ t z, e t z = z + χ z • d t := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (bump_shift χ)
  let b : ContDiffBump (0 : ℂ) := ⟨ε/2,ε,half_pos hε,half_lt_self hε⟩
  let d (w : ℂ) := b w • w
  have hd (w : ℂ) : dist (d w) 0 < ε := by
    unfold d
    by_cases hw : dist w 0 < ε
    · rw [dist_zero_right] at hw
      rw [dist_zero_right,norm_smul,Real.norm_of_nonneg b.nonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) b.le_one) hw
    rw [b.zero_of_le_dist (le_of_not_gt hw),zero_smul,dist_self]
    exact hε
  choose e he using fun w => h (hd w)
  refine ⟨e,d,?_,?_,he⟩
  · filter_upwards [closedBall_mem_nhds _ b.rIn_pos] with t ht
    simp [d,b.one_of_mem_closedBall ht]
  simp only [he,d]
  exact continuous_snd.add ((χ.continuous.comp continuous_snd).smul
    ((b.continuous.comp continuous_fst).smul continuous_fst))

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
