import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskLifted

/-! Rotate the labels in an arbitrary embedded open disk and fix the complement. -/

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

local notation "A₀" => φ '' ball (0 : ℂ) 1
local notation "B₀" => φ '' closedBall (0 : ℂ) 1


def diskSpin (t : ℝ) (x : M) : M := by
  classical
  exact if x ∈ range φ then φ (spin t (invFun φ x)) else x

omit [T2Space M] in
include hφ in
theorem diskSpin_read (t : ℝ) (u : ℂ) : diskSpin φ t (φ u) = φ (spin t u) := by
  rw [diskSpin,ite_eq_left (mem_range_self _),leftInverse_invFun hφ.injective u]

omit [T2Space M] in
include hφ in
theorem diskSpin_out (t : ℝ) {x : M} (hx : x ∉ A₀) : diskSpin φ t x = x := by
  by_cases h : x ∈ range φ
  · obtain ⟨z,rfl⟩ := h
    have he : 1 ≤ ‖z‖ := le_of_not_gt fun hn => hx ⟨z,mem_ball_zero_iff.mpr hn,rfl⟩
    rw [diskSpin_read φ hφ,spin_outer t he]
  rw [diskSpin,ite_eq_right h]

omit [T2Space M] in
include hφ in
theorem diskSpin_inv (t : ℝ) (x : M) : diskSpin φ (-t) (diskSpin φ t x) = x := by
  by_cases h : x ∈ A₀
  · obtain ⟨u,_,rfl⟩ := h
    rw [diskSpin_read φ hφ,diskSpin_read φ hφ,spin_inv]
  rw [diskSpin_out φ hφ t h,diskSpin_out φ hφ _ h]

include hφ in
theorem diskSpin_continuous :
    Continuous (fun x : ℝ × M => diskSpin φ x.1 x.2) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  by_cases h : v.2 ∈ range φ
  · have hc : ContinuousAt (invFun φ) v.2 :=
      hφ.isEmbedding.isInducing.continuousAt_iff.mpr
        (continuousAt_id.congr ((hφ.isOpen_range.eventually_mem h).mono
          fun _ hu => (invFun_eq hu).symm))
    have hh := hφ.continuous.continuousAt.comp
      (spin_continuous.continuousAt.comp
        (continuous_fst.continuousAt.prodMk (hc.comp continuous_snd.continuousAt)))
    apply hh.congr
    filter_upwards [continuous_snd.continuousAt.eventually
      (hφ.isOpen_range.eventually_mem h)] with z hz
    simp only [diskSpin,ite_eq_left hz,Function.comp_apply]
  have hv : v.2 ∉ B₀ := fun hm => h (image_subset_range _ _ hm)
  have hs : IsClosed (B₀) := ((isCompact_closedBall _ _).image hφ.continuous).isClosed
  apply continuous_snd.continuousAt.congr
  filter_upwards [continuous_snd.continuousAt.eventually
    (hs.isOpen_compl.eventually_mem hv)] with z hz
  exact (diskSpin_out φ hφ z.1 (fun hm => hz (image_mono ball_subset_closedBall hm))).symm

def turnMap (h : _root_.Topology.IsOpenEmbedding φ) (t : ℝ) : M ≃ₜ M where
  toFun := diskSpin φ t
  invFun := diskSpin φ (-t)
  left_inv := diskSpin_inv φ h t
  right_inv x := by simpa only [neg_neg] using diskSpin_inv φ h (-t) x
  continuous_toFun := (diskSpin_continuous φ h).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (diskSpin_continuous φ h).comp (continuous_const.prodMk continuous_id)

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
