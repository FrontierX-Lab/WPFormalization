import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskFinite

/-! The new point turns once positively in the original finite coordinate. -/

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
local notation "D₀" => ball (0 : ℂ) 1
local notation "b₀" => (univUnitBall : OpenPartialHomeomorph ℂ ℂ)

def moving (H : ℂ ≃ₜ ℂ) (z : Circle) : ℂ := b₀ (H.symm ((z : ℂ) * (1 / 2)))

theorem moving_closed (H : ℂ ≃ₜ ℂ) {y : ℂ} (hy : y ∈ D₀) (hH : H ((b₀).symm y) = 1 / 2) :
    moving H (circleParam 0) = y := by
  have h : (circleParam 0 : ℂ) = 1 := by simp [circleParam]
  rw [moving,h,one_mul,← hH,H.symm_apply_apply,(b₀).right_inv hy]

theorem moving_turn (H : ℂ ≃ₜ ℂ) {K : Set ℂ}
    (hK : IsCompact K) (hH : EqOn H id Kᶜ) (h₀ : H 0 = 0) :
    ∃ (hc : Continuous (moving H)) (hn : ∀ u, moving H u ≠ 0),
      turn (moving H) hc hn = 1 := by
  let f (z : Circle) := H.symm ((z : ℂ) * (1 / 2))
  have hf : Continuous f := H.symm.continuous.comp (continuous_subtype_val.mul continuous_const)
  have he (z : Circle) : H (f z) = (z : ℂ) * (1 / 2) := H.apply_symm_apply _
  have hn (z) : f z ≠ 0 := fun hz => (mul_ne_zero z.coe_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0))
    ((he z).symm.trans ((congrArg H hz).trans h₀))
  have h (z : Circle) : H (f z) ≠ 0 := by rw [he]; exact mul_ne_zero z.coe_ne_zero (by norm_num)
  have ht : turn f hf hn = 1 := by
    have hw := turn_frame (f := f) H hK hH 0 hn hf
    rw [turn_value (hf := hf) (hp := hn) (hn := hn) rfl,
      turn_value (f := fun z => H (f z)) (hf := H.continuous.comp hf)
        (hp := fun z => H.injective.ne (hn z))
        (hn := h) h₀] at hw
    rw [hw]
    have hu := turn_scale continuous_subtype_val (fun z : Circle => z.coe_ne_zero)
      (by norm_num : (1 / 2 : ℂ) ≠ 0)
    refine Eq.trans (turn_near ?_) (hu.trans turn_id)
    intro z
    rw [← he,sub_self,norm_zero]
    exact norm_pos_iff.mpr (h z)
  let Q (v : I × Circle) :=
    (Real.sqrt (1 + v.1.val * ‖f v.2‖^2))⁻¹ • f v.2
  have hQ (v : I × Circle) : Real.sqrt (1 + v.1.val * ‖f v.2‖^2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by have := v.1.property.1; positivity)
  have hc : Continuous Q :=
    ((continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
      ((hf.comp continuous_snd).norm.pow 2))).sqrt.inv₀ hQ).smul (hf.comp continuous_snd)
  have hp (v) : Q v ≠ 0 := smul_ne_zero (inv_ne_zero (hQ v)) (hn _)
  have h1 (z) : Q (1, z) = moving H z := by
    simp [Q,moving,f,univUnitBall_apply]
  refine ⟨(hc.comp (continuous_const (y := (1 : I)) |>.prodMk continuous_id)).congr h1,
    fun z => h1 z ▸ hp (1, z),?_⟩
  exact (turn_homotopy Q hc hp (fun z => by simp [Q]) h1).symm.trans ht

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
