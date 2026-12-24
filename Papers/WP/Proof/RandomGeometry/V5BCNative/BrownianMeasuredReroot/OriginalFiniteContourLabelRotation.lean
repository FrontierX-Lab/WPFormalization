import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteContourChainRotation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourProjectionInward

/-! The original primitive label costs commute with contour rotation and
recentering. Consequently the original chain metric has the expected
rotation as soon as the actual lifetime tree is rotated. -/

noncomputable section
set_option autoImplicit false

open scoped unitInterval ENNReal
open Set
open scoped ContinuousMap

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

private theorem rotatedLabel_on_original_time (r t : I) (z : ℝ → ℝ) :
    rotatedUnitContourLabels r z t = z (finiteContourRotate r t) :=
  rotatedUnitContourLabels_apply r z t

private theorem rotatedUnitContourLabels_seam (r : I) (z : ℝ → ℝ) (hz : z 1 = z 0) :
    rotatedUnitContourLabels r z 1 = rotatedUnitContourLabels r z 0 := by
  have h0 : rotatedUnitContourLabels r z 0 = z r :=
    (rotatedLabel_on_original_time r 0 z).trans
      (congrArg (fun t : I => z t) (finiteContourRotate_zero r))
  rw [h0, rotatedUnitContourLabels_apply]
  by_cases hr : (r : ℝ) = 0
  · rw [hr, zero_add, ite_eq_left le_rfl, hz]
  · have hr' : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 (Ne.symm hr)
    rw [ite_eq_right (show ¬ (r : ℝ) + 1 ≤ 1 by linarith), add_sub_cancel_right]

private theorem reversedUnitContourLabels_eqOn (r : I) (z : ℝ → ℝ) (hz : z 1 = z 0) :
    EqOn (rotatedUnitContourLabels (finiteContourRotationComplement r)
      (rotatedUnitContourLabels r z)) z (Icc (0 : ℝ) 1) := by
  let a := finiteContourRotationComplement r
  have ha : finiteContourRotationComplement a = r := by
    apply Subtype.ext
    change 1 - (1 - (r : ℝ)) = (r : ℝ)
    ring
  intro x hx
  let t : I := ⟨x, hx⟩
  change rotatedUnitContourLabels a (rotatedUnitContourLabels r z) t = z t
  rw [rotatedLabel_on_original_time a t, rotatedLabel_on_original_time]
  have hComp := finiteContourRotate_complement a t
  rw [ha] at hComp
  rw [hComp]
  by_cases ht : t = 0
  · rw [ite_eq_left ht, ht]
    exact hz
  · rw [ite_eq_right ht]

/-- The actual rotated and recentered labels give the original chain metric
on the rotated times, provided the underlying literal lifetime relations match. -/
theorem finiteContourChainEDistance_rotate_recenter_labels (r : I) (e E z : ℝ → ℝ)
    (hz : Continuous z) (hSeam : z 1 = z 0)
    (hE0 : E 0 = 0) (hE1 : E 1 = 0) (hEpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ E x)
    (hTree : ∀ s t : I, finiteTreeSame 1 E s t →
      finiteTreeSame 1 e (finiteContourRotate r s) (finiteContourRotate r t))
    (hTreeBack : ∀ s t : I, finiteTreeSame 1 e s t →
      finiteTreeSame 1 E (finiteContourRotate (finiteContourRotationComplement r) s)
        (finiteContourRotate (finiteContourRotationComplement r) t))
    (s t : I) :
    chainEDistance (finiteTreeSame 1 E)
        (finiteCost 1 (fun x => rotatedUnitContourLabels r z x - z r)) s t =
      chainEDistance (finiteTreeSame 1 e) (finiteCost 1 z)
        (finiteContourRotate r s) (finiteContourRotate r t) := by
  let a := finiteContourRotationComplement r
  let L := rotatedUnitContourLabels r z
  let Z : ℝ → ℝ := fun x => L x - z r
  have hContinuous : Continuous L := continuous_rotatedUnitContourLabels r z hz hSeam
  have hCentre (u v : I) : finiteCost 1 Z u v = finiteCost 1 L u v :=
    congrArg ENNReal.ofReal (circleLabelCost_subtract_root 1 L hContinuous (z r) u v)
  have hCost (u v : I) : finiteCost 1 z (finiteContourRotate r u) (finiteContourRotate r v) ≤
      finiteCost 1 Z u v := by
    have h := circleLabelCost_rotate_unit r z hSeam u v
      (finiteContourRotate r u) (finiteContourRotate r v) rfl rfl
    exact (((hCentre u v).trans (congrArg ENNReal.ofReal h)).symm).le
  have hCostBack (u v : I) : finiteCost 1 Z (finiteContourRotate a u) (finiteContourRotate a v) ≤
      finiteCost 1 z u v := by
    have h := circleLabelCost_rotate_unit a L (rotatedUnitContourLabels_seam r z hSeam) u v
      (finiteContourRotate a u) (finiteContourRotate a v) rfl rfl
    have hRead := circleLabelCost_eqOn_unit (reversedUnitContourLabels_eqOn r z hSeam) u v
    exact ((hCentre _ _).trans (congrArg ENNReal.ofReal (h.symm.trans hRead))).le
  exact finiteContourChainEDistance_rotate r e z E Z
    (finiteTreeSame_zero_one_of_nonneg E hE0 hE1 hEpos) hTree hTreeBack hCost hCostBack s t

/-- The actual rerooted lifetime identifies precisely those pairs identified
at the original rotated times. -/
theorem finiteTreeSame_rerootedUnitContourLifetime_iff (e : C(ℝ, ℝ))
    (h0 : e 0 = 0) (h1 : e 1 = 0) (hE : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x)
    (r s t : I) :
    finiteTreeSame 1 (rerootedUnitContourLifetime r e) s t ↔
      finiteTreeSame 1 e (finiteContourRotate r s) (finiteContourRotate r t) := by
  change (intervalLabelCost (rerootedUnitContourLifetime r e) s t = 0) ↔
    intervalLabelCost e (finiteContourRotate r s) (finiteContourRotate r t) = 0
  rw [intervalLabelCost_reroot_unit e e.continuous h0 h1 hE r s t
    (finiteContourRotate r s) (finiteContourRotate r t) rfl rfl]

private theorem intervalLabelCost_symm (e : ℝ → ℝ) (s t : ℝ) :
    intervalLabelCost e s t = intervalLabelCost e t s := by
  unfold intervalLabelCost
  rw [uIcc_comm, add_comm (e s) (e t)]

private theorem intervalLabelCost_originalSeam (e : ℝ → ℝ)
    (h0 : e 0 = 0) (h1 : e 1 = 0) (hE : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x)
    (s t : I) :
    intervalLabelCost e ((if s = 0 then 1 else s : I) : ℝ)
        ((if t = 0 then 1 else t : I) : ℝ) =
      intervalLabelCost e s t := by
  have hRight (a b : I) :
      intervalLabelCost e a ((if b = 0 then 1 else b : I) : ℝ) =
        intervalLabelCost e a b := by
    by_cases hb : b = 0
    · subst b
      rw [ite_eq_left rfl]
      exact intervalLabelCost_unit_seam e h0 h1 hE a
    · rw [ite_eq_right hb]
  rw [hRight, intervalLabelCost_symm e _ t, hRight, intervalLabelCost_symm e t s]

/-- The inverse rotation preserves the original finite lifetime relation,
including the two representatives of the seam. -/
theorem finiteTreeSame_rerootedUnitContourLifetime_complement (e : C(ℝ, ℝ))
    (h0 : e 0 = 0) (h1 : e 1 = 0) (hE : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x)
    (r s t : I) (h : finiteTreeSame 1 e s t) :
    finiteTreeSame 1 (rerootedUnitContourLifetime r e)
      (finiteContourRotate (finiteContourRotationComplement r) s)
      (finiteContourRotate (finiteContourRotationComplement r) t) := by
  let a := finiteContourRotationComplement r
  have ha : finiteContourRotationComplement a = r := by
    apply Subtype.ext
    change 1 - (1 - (r : ℝ)) = (r : ℝ)
    ring
  apply (finiteTreeSame_rerootedUnitContourLifetime_iff e h0 h1 hE r
    (finiteContourRotate a s) (finiteContourRotate a t)).2
  rw [← ha, finiteContourRotate_complement a s, finiteContourRotate_complement a t]
  change intervalLabelCost e ((if s = 0 then 1 else s : I) : ℝ)
    ((if t = 0 then 1 else t : I) : ℝ) = 0
  rwa [intervalLabelCost_originalSeam e h0 h1 hE]

/-- Simultaneously recoding the original lifetime and labels gives the same
chain distances at rotated contour times. -/
theorem finiteContourChainEDistance_rotate_original_lifetime_and_labels
    (r : I) (e z : C(ℝ, ℝ)) (h0 : e 0 = 0) (h1 : e 1 = 0)
    (hE : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x) (hz : z 1 = z 0) (s t : I) :
    chainEDistance (finiteTreeSame 1 (rerootedUnitContourLifetime r e))
        (finiteCost 1 (fun x => rotatedUnitContourLabels r z x - z r)) s t =
      chainEDistance (finiteTreeSame 1 e) (finiteCost 1 z)
        (finiteContourRotate r s) (finiteContourRotate r t) := by
  obtain ⟨_, hE0, hE1, hEpos⟩ := rerootedUnitContourLifetime_rooted e h0 h1 hE r
  exact finiteContourChainEDistance_rotate_recenter_labels r e
    (rerootedUnitContourLifetime r e) z z.continuous hz hE0 hE1 (fun x _ => hEpos x)
    (fun u v => (finiteTreeSame_rerootedUnitContourLifetime_iff e h0 h1 hE r u v).1)
    (finiteTreeSame_rerootedUnitContourLifetime_complement e h0 h1 hE r) s t

end WP.V5.Brownian.MeasuredReroot
