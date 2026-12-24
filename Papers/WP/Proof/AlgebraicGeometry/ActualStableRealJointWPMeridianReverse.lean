import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianHomotopy

/-! Lift one clockwise revolution through the actual parametrized waist. -/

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
open scoped unitInterval

theorem reverse_path (U : C(ℝ, ℝ)) (hi : Injective U) {b : ℝ}
    (hb : b = 1 ∨ b = -1) (hp : ∀ x, U (x + 1) = U x + b) :
    ∃ v : C(I, ℝ), v 0 = 0 ∧ v 1 = -b ∧ ∀ t, U (v t) = U 0 - t.val := by
  have hne : -b ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  have he : U (-b) = U 0 - 1 := by
    rcases hb with h | h
    · have hx := hp (-1)
      rw [neg_add_cancel,h] at hx
      rw [h]
      linarith
    · have hx := hp 0
      rw [zero_add,h] at hx
      rw [h, neg_neg]
      linarith
  let g (t : I) := U (-b * t.val)
  have hg : Continuous g := U.continuous.comp (continuous_const.mul continuous_subtype_val)
  have hg0 : g 0 = U 0 := by simp [g]
  have hg1 : g 1 = U 0 - 1 := by simp [g,he]
  have hinj : Injective g := fun _ _ h => Subtype.ext (mul_left_cancel₀ hne (hi h))
  have hmem (t : I) : U 0 - t.val ∈ range g := by
    have hv : U 0 - t.val ∈ Icc (g 1) (g 0) := by
      rw [hg1,hg0]
      exact ⟨sub_le_sub_left t.property.2 _, sub_le_self _ t.property.1⟩
    exact image_subset_range _ _ (isPreconnected_univ.intermediate_value
      (mem_univ 1) (mem_univ 0) hg.continuousOn hv)
  let J := (hg.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  let a' (t : I) : range g := ⟨_,hmem t⟩
  have hc : Continuous a' := (continuous_const.sub continuous_subtype_val).subtype_mk _
  let v : C(I, ℝ) := ⟨fun t => -b * (J.symm (a' t)).val,
    continuous_const.mul (continuous_subtype_val.comp (J.symm.continuous.comp hc))⟩
  have h (t : I) : U (v t) = U 0 - t.val := congrArg Subtype.val (J.apply_symm_apply (a' t))
  exact ⟨v,hi (by simpa using h 0),hi (by simpa [he] using h 1),h⟩

include hr in
theorem clockwise (U : C(ℝ, ℝ)) (hi : Injective U)
    (hu : ∀ x, circleParam (U x) = ρ (circleParam x))
    {b : ℝ} (hb : b = 1 ∨ b = -1) (hp : ∀ x, U (x + 1) = U x + b) :
    ∃ q : C(I, ℍ), q 0 = a.axis 0 ∧ q 1 = a.axis (-b * a.period) ∧
      ∀ t, f (q t) = (circleParam (-(t:ℝ)) : ℂ) * f (a.axis 0) := by
  obtain ⟨v,h0,h1,hv⟩ := reverse_path U hi hb hp
  let q : C(I, ℍ) := ⟨fun t => a.axis (v t * a.period),
    a.isometry.continuous.comp (v.continuous.mul continuous_const)⟩
  refine ⟨q,by simp [q,h0],by simp [q,h1],fun t => ?_⟩
  have h := read_axis P e H ρ hr 0
  rw [zero_mul,←hu] at h
  change f (a.axis (v t * a.period)) = _
  rw [read_axis P e H ρ hr,←hu,h,hv]
  have he : (circleParam ((U 0) - t.val) : Circle) =
      (circleParam (-(t:ℝ)) : Circle) * (circleParam (U 0) : Circle) := by
    unfold circleParam
    rw [←AddCircle.toCircle_add,←AddCircle.coe_add,sub_eq_add_neg,add_comm]
  exact congrArg (fun z : Circle => (z:ℂ)) he

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
