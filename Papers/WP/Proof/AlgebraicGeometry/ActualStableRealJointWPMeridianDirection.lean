import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianShores
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianLog

/-! The true left shore is inside exactly when the angular lift increases by one turn. -/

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

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val
local notation "Root" => referenceCentre P (Fin.last 3)
local notation "Base" => Physical.Holonomy.Goldman.Periods.Filling.punctured (Root)

variable (e : Physical.Holonomy.Goldman.Periods.Filling.punctured (referenceCentre P (Fin.last 3))
    ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) (H : ℂ ≃ₜ ℂ)

variable {a : PSLAxis R.val} (s : CutSides a) (ρ : Circle ≃ₜ Circle)
local notation "f" => planeRead P e H
variable (hr : ∀ u : unitInterval, planeRead P e H (a.axis (u.val * a.period)) =
    (ρ (circleParam u.val) : ℂ))
open scoped Real

theorem sign_along {g : ℂ → ℂ} {d b : ℝ} (hd : 0 < d) (hb : b ≠ 0)
    (U : C(ℝ, ℝ)) (hi : Injective U) (hp : ∀ x, U (x + 1) = U x + b)
    (h : ∀ x : ℝ, g (x : ℂ) = (circleParam (U (x / d)) : ℂ)) :
    ∀ᶠ (x : ℝ) in 𝓝 (0 : ℝ), x ≠ 0 → 0 < (flatten (g 0) (g x)).re * x * b := by
  have h0 : g 0 = (circleParam (U 0) : ℂ) := by simpa using h 0
  have hn : g 0 ≠ 0 := h0.symm ▸ Circle.coe_ne_zero _
  have hc : Continuous (fun x : ℝ => |U (x/d) - U 0|) := by fun_prop
  have hv : ∀ᶠ x in 𝓝 (0 : ℝ), |U (x/d)-U 0| < 1 / 2 :=
    hc.continuousAt.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hv] with x hx hx'
  have he := (h x).trans (angle_ratio _ (U 0))
  rw [← h0] at he
  rw [he,flatten_near hn _ hx]
  have ht := angle_sign U hi hb hp (div_ne_zero hx' hd.ne')
  have hk := mul_pos (mul_pos (show 0 < 2 * π by positivity) ht) hd
  convert hk using 1
  field_simp

include hr in
theorem direction {K : Set ℂ} (hk : IsCompact K) (hh : EqOn H id Kᶜ)
    (U : C(ℝ, ℝ)) (hi : Injective U) (hu : ∀ x, circleParam (U x) = ρ (circleParam x))
    {b : ℝ} (hb : b = 1 ∨ b = -1) (hp : ∀ x, U (x + 1) = U x + b) :
    (b = 1 ∧ (∀ z ∈ componentRegion a s.left, ‖f z‖ < 1) ∧
      (∀ z ∈ componentRegion a s.right, 1 < ‖f z‖)) ∨
    (b = -1 ∧ (∀ z ∈ componentRegion a s.left, 1 < ‖f z‖) ∧
      (∀ z ∈ componentRegion a s.right, ‖f z‖ < 1)) := by
  obtain ⟨γ,ha,hγ,⟨δ,hδ,hj⟩,hs⟩ := axis_sides s
  let g := f ∘ γ
  have hbase := positive_base P e H hk hh γ hγ hδ hj
  have hc : ContinuousAt g 0 := (read_continuous P e H).continuousAt.comp hγ.continuousAt
  have h (x : ℝ) : g (x : ℂ) = (circleParam (U (x / a.period)) : ℂ) := by
    have hx := read_axis P e H ρ hr (x / a.period)
    rw [div_mul_cancel₀ _ a.period_pos.ne'] at hx
    rw [hu]
    exact (congrArg f (ha x)).trans hx
  have h0 : ‖g 0‖ = 1 := by simpa using
    (congrArg norm (h 0)).trans (Circle.norm_coe _)
  have hn : g 0 ≠ 0 := norm_ne_zero_iff.mp (h0 ▸ one_ne_zero)
  have hpos := positive_flatten hbase hc hn
  have hb' : b ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  have he := sign_along a.period_pos hb' U hi hp h
  by_contra hneg
  apply not_opposite hpos (flatten_at hn) hb'
  have hz : ∀ᶠ z in 𝓝 (0 : ℂ), g z ≠ 0 := hc.eventually (eventually_ne_nhds hn)
  filter_upwards [hs, hz, (Complex.continuous_re.continuousAt (x := 0)).eventually he]
    with z hside hz' hreal hz0
  by_cases hzi : z.im = 0
  · left
    have hr' : (z.re : ℂ) = z := Complex.ext rfl (by simp [hzi])
    have hnz : z.re ≠ 0 := fun hh' => hz0 (by rw [← hr',hh',Complex.ofReal_zero])
    exact (show 0 < (flatten (g 0) (g z)).re * z.re * b from by
      have hv := hreal hnz
      rw [hr'] at hv
      exact hv)
  right
  change (flatten (g 0) (g z)).im * z.im * b < 0
  rw [flatten_im h0]
  rcases opposite P e H s ρ hr with hS | hS
  · have hb'' := hb.resolve_left fun h' => hneg (Or.inl ⟨h',hS⟩)
    rw [hb'',mul_neg_one,neg_lt_zero]
    rcases lt_or_gt_of_ne hzi with hlt | hgt
    · exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.log_pos (hS.2 _ (hside.2 hlt)))) hlt
    · exact mul_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hz')
        (hS.1 _ (hside.1 hgt)))) hgt
  · have hb'' := hb.resolve_right fun h' => hneg (Or.inr ⟨h',hS⟩)
    rw [hb'',mul_one]
    rcases lt_or_gt_of_ne hzi with hlt | hgt
    · exact mul_neg_of_pos_of_neg (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hz')
        (hS.2 _ (hside.2 hlt)))) hlt
    · exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.log_pos (hS.1 _ (hside.1 hgt)))) hgt

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
