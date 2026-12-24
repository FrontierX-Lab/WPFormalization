import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSinglePullback

/-! A positive signed cuff formula gives every twist vector in the chosen coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open SmoothCurves

theorem angle_coordinate (h : ContDiffAt ℝ 1 (coords F ∘ m) x) (v : V) (k : Fin d₀) :
    angleVelocity F m x v k = (split g n (fderiv ℝ (coords F ∘ m) x v)).2 k := by
  have he : (fun y => raw F (m y) k) =
      fun y => (coords F ∘ m) y (ordered d₀ (.inr k)) := by
    funext y
    rw [Function.comp_apply, ← split_twist g n (coords F (m y)) k, coords,
      MeasurableEquiv.apply_symm_apply]
    rfl
  rw [angleVelocity, he, phase_projection h, split_twist]

theorem twist_signed_cuffs {i : Idx} {N : Scalar hr L}
    (h : ContDiffAt ℝ 1 (coords F ∘ m) x) (hp : N.Positive i x)
    (he : ∀ v w, N.levi i x v w = cuffPairing F m x v w) :
    N.TwistEquations i x (coords F ∘ m) := by
  have hm := h.differentiableAt one_ne_zero
  let A := fderiv ℝ (coords F ∘ m) x
  have hi : Function.Injective A.toLinearMap := by
    intro v w hv
    by_contra hn
    have hz : fderiv ℝ (coords F ∘ m) x (v - w) = 0 :=
      (map_sub _ _ _).trans (sub_eq_zero.mpr hv)
    have hc := hp (v - w) (sub_ne_zero.mpr hn)
    rw [he, cuffPairing] at hc
    apply (ne_of_gt hc)
    apply Finset.sum_eq_zero
    intro j _
    rw [cuff_derivative F m j hm, angle_coordinate F h (v - w), hz,
      split_length, split_twist]
    simp
  refine ⟨h, fun j => ?_⟩
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hi) (twist j)
  change fderiv ℝ (coords F ∘ m) x w = twist j at hw
  refine ⟨w, 1, one_mul _, hw, fun v => ?_⟩
  rw [he, cuffPairing, one_mul, ← cuff_derivative F m j hm]
  have h₁ (k : Fin d₀) : fderiv ℝ (cuff D k ∘ m) x w = 0 := by
    rw [cuff_derivative F m k hm, hw, split_twist_left]
  have h₂ (k : Fin d₀) : angleVelocity F m x w k = if k = j then 1 else 0 := by
    rw [angle_coordinate F h, hw, split_twist_right]
  simp only [h₁, h₂, zero_mul, sub_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
