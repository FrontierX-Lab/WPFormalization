import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianPlane

/-! Real angle lifts of the actual oriented waist and the sign of their displacement. -/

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

theorem param_period : Function.Periodic circleParam 1 := by
  intro t
  unfold circleParam
  rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]

theorem read_axis (hr : ∀ u : unitInterval, f (a.axis (u.val * a.period)) =
    (ρ (circleParam u.val) : ℂ)) (t : ℝ) :
    f (a.axis (t * a.period)) = (ρ (circleParam t) : ℂ) := by
  have hp : Function.Periodic (fun x : ℝ => f (a.axis (x * a.period))) 1 := by
    intro x
    dsimp only
    rw [add_mul, one_mul, ← a.translates]
    exact read_deck P e H a.deck _
  let u := toIcoMod zero_lt_one 0 t
  have hu : u ∈ unitInterval :=
    Ico_subset_Icc_self (toIcoMod_mem_Ico' zero_lt_one t)
  have hf : f (a.axis (u * a.period)) = f (a.axis (t * a.period)) :=
    hp.sub_zsmul_eq (toIcoDiv zero_lt_one 0 t)
  have he : circleParam u = circleParam t :=
    param_period.sub_zsmul_eq (toIcoDiv zero_lt_one 0 t)
  rw [←hf,←he]
  exact hr ⟨u,hu⟩

theorem angle :
    ∃ U : C(ℝ, ℝ), Injective U ∧ (∀ x, circleParam (U x) = ρ (circleParam x)) ∧
      ∃ b : ℝ, (b = 1 ∨ b = -1) ∧ ∀ x, U (x + 1) = U x + b := by
  let T : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  obtain ⟨U,hi,he,b,hb,h⟩ := WP.Topology.SimpleLoopPrimitive.circle_homeomorph_global_real_lift
    (T.trans (ρ.trans T.symm))
  refine ⟨U,hi,fun x => ?_,(b:ℝ),?_,h⟩
  · have hT (u : ℝ) : T (u : UnitAddCircle) = circleParam u :=
      AddCircle.homeomorphCircle_apply one_ne_zero _
    rw [←hT,he]
    exact (T.apply_symm_apply _).trans (congrArg ρ (hT x))
  · rcases hb with rfl | rfl <;> norm_num

theorem angle_sign (U : C(ℝ, ℝ)) (hi : Injective U) {b : ℝ} (hb : b ≠ 0)
    (hp : ∀ x, U (x + 1) = U x + b) {x : ℝ} (hx : x ≠ 0) :
    0 < (U x - U 0) * x * b := by
  let v (t : ℝ) := (U t - U 0) * t * b
  have hc : Continuous v := by dsimp [v]; fun_prop
  have hn (t : ℝ) (ht : t ≠ 0) : v t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hi.ne ht)) ht) hb
  have hstep (t : ℝ) (ht : 0 < v t) (S : Set ℝ) (hs : IsPreconnected S)
      (hu : x ∈ S) (hv : t ∈ S) (h0 : (0:ℝ) ∉ S) : 0 < v x := by
    by_contra! hg
    obtain ⟨y,hy,he⟩ := hs.intermediate_value hu hv hc.continuousOn ⟨hg,ht.le⟩
    exact hn y (fun h => h0 (h ▸ hy)) he
  rcases lt_or_gt_of_ne hx with h | h
  · refine hstep (-1) ?_ (Iio 0) isPreconnected_Iio h (by simp) (by simp)
    have he := hp (-1)
    rw [neg_add_cancel] at he
    dsimp [v]
    rw [he]
    nlinarith [sq_pos_of_ne_zero hb]
  · refine hstep 1 ?_ (Ioi 0) isPreconnected_Ioi h (by simp) (by simp)
    have he := hp 0
    rw [zero_add] at he
    dsimp [v]
    rw [he]
    nlinarith [sq_pos_of_ne_zero hb]

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
