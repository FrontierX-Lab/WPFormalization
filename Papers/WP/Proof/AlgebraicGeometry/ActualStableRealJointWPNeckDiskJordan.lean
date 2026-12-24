import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskEssential

/-! The actual projected cuff in any open disk is a planar Jordan curve. -/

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

open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive
variable (haxis : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) ∈ range φ)

omit [T2Space M] in
include haxis hφ s in
theorem jordan :
    ∃ A : ℂ ≃ₜ ℂ, ∀ u : I, p (a.axis (u.val * a.period)) = φ (A (circleParam u.val)) := by
  let v : I → ℍ := fun u => a.axis (u.val * a.period)
  let w := invFun φ ∘ p ∘ v
  have he (u) : φ (w u) = p (v u) := invFun_eq (haxis u)
  have hw : Continuous w := hφ.isEmbedding.isInducing.continuous_iff.mpr (by
    rw [show φ ∘ w = p ∘ v from funext he]
    exact E.continuous.comp ((projection_local R).continuous.comp
      (a.isometry.continuous.comp (continuous_subtype_val.mul continuous_const))))
  have hc : w 0 = w 1 := by
    apply hφ.injective
    rw [he,he]
    change E (referenceProjection R (a.axis (0 * a.period))) =
      E (referenceProjection R (a.axis (1 * a.period)))
    rw [zero_mul,one_mul,← zero_add a.period,← a.translates,projection_deck]
  let f : ClosedLoop ℂ := ⟨⟨w,hw⟩,hc⟩
  have hi : f.Simple := by
    intro t ht u hu h
    have hp : p (v t) = p (v u) := (he _).symm.trans ((congrArg φ h).trans (he _))
    obtain ⟨d,hd⟩ := read_eq E hp
    have hq := (projection_eq_iff R.val (v t) (v u)).mpr ⟨d,hd⟩
    have hmem {x : I} (hx : x ∈ Ico (0 : I) 1) : x.val * a.period ∈ Ico (0 : ℝ) a.period :=
      ⟨mul_nonneg x.property.1 a.period_pos.le,by
        simpa only [one_mul] using
          mul_lt_mul_of_pos_right (show x.val < 1 from hx.2) a.period_pos⟩
    exact Subtype.ext (mul_right_cancel₀ a.period_pos.ne'
      (axis_injective s (hmem ht) (hmem hu) hq))
  obtain ⟨A,hA⟩ := WP.Topology.PlanarJordan.extend_circle (sphereMap f)
    (sphereMap_injective f hi)
  refine ⟨A,fun u => ?_⟩
  rw [hA,sphereMap_circleParam]
  exact (he u).symm

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
