import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPPhysicalCutShoreFrontier
import Papers.WP.Proof.Geometry.ActualFiniteCutPeriodicBoundary

/-! A single translated representative of the original singleton cut
is literally the original physical waist with its primitive generator. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Stage1.CoherentLift
open scoped UpperHalfPlane MatrixGroups Pointwise

variable {Γ : SurfaceGroup} (a : PSLAxis Γ) (l : SL2Lift (Deck Γ))
  [IsCancelSMul l.group ℍ]

local notation "c" => actualWPLiftedCutClass a l
local notation "F" => ({c} : Finset (Classes.Primitive l.group))

private theorem axisLift_eq_of_same_generator (d : l.group) (A : ℝ → ℍ)
    (hA : Isometry A) (P : ℝ) (hP : 0 < P)
    (hTrans : ∀ t, (cutLiftGenerator l.group c d : SL(2, ℝ)) • A t = A (t + P)) :
    axisLift l.group c d = range A := by
  let g : SL(2, ℝ) := cutLiftGenerator l.group c d
  have hg := Axial.AxisClassification.hyperbolic_of_positive_axis g A hA P hP hTrans
  have hOld := Axial.Uniqueness.range_axis_eq g hg (cutLiftAxis l.group c d)
    (cutLiftAxis_isometry l.group c d) (Classes.length l.group c)
    (Classes.length_pos l.group c) (cutLiftGenerator_translates l.group c d)
  have hNew := Axial.Uniqueness.range_axis_eq g hg A hA P hP hTrans
  rw [← cutLiftAxis_range l.group c d]
  exact hOld.trans hNew.symm

/-- The selected translated real line is the waist itself, with primitive
linear generator projecting to the original deck element or its inverse. -/
theorem actualWPPhysicalCut_exists_waistLift :
    ∃ d : l.group, axisLift l.group c d = axisWall a ∧
      (l.equivalence (cutLiftGenerator l.group c d) = a.deck ∨
        l.equivalence (cutLiftGenerator l.group c d) = a.deck⁻¹) := by
  let u := Classes.representative l.group c
  let v := actualWPLiftedRawAxis a l
  have hClass : Classes.classOf l.group u = Classes.classOf l.group v :=
    Classes.class_representative l.group c
  have hRel := (Classes.class_eq_iff l.group u v).mp hClass
  obtain ⟨d, hd | hd⟩ := conjugateOrInverse_pullback l.group hRel
  · have hGen : cutLiftGenerator l.group c d = l.equivalence.symm a.deck := by
      simpa only [v, actualWPLiftedRawAxis, MulEquiv.symm_apply_apply, cutLiftGenerator, u]
        using hd.symm
    have ht (t : ℝ) : (cutLiftGenerator l.group c d : SL(2, ℝ)) • a.axis t =
        a.axis (t + a.period) := by
      rw [hGen, ← lift_action (Deck Γ) l, l.equivalence.apply_symm_apply, a.translates]
    refine ⟨d, axisLift_eq_of_same_generator a l d a.axis a.isometry a.period a.period_pos ht, ?_⟩
    exact Or.inl (by rw [hGen, l.equivalence.apply_symm_apply])
  · have hGen : cutLiftGenerator l.group c d = (l.equivalence.symm a.deck)⁻¹ := by
      have h := congrArg Inv.inv hd
      simp only [v, actualWPLiftedRawAxis, MulEquiv.symm_apply_apply, mul_inv_rev,
        inv_inv, cutLiftGenerator, u] at h ⊢
      simpa only [mul_assoc] using h.symm
    let A (t : ℝ) := a.axis (-t)
    have hA : Isometry A := a.isometry.comp (Isometry.of_dist_eq
      (fun s t : ℝ => by simp only [dist_neg_neg]))
    have hRaw (t : ℝ) : ((l.equivalence.symm a.deck : l.group) : SL(2, ℝ)) • a.axis t =
        a.axis (t + a.period) := by
      rw [← lift_action (Deck Γ) l, l.equivalence.apply_symm_apply, a.translates]
    have ht (t : ℝ) : (cutLiftGenerator l.group c d : SL(2, ℝ)) • A t =
        A (t + a.period) := by
      rw [hGen]
      change (((l.equivalence.symm a.deck : l.group) : SL(2, ℝ))⁻¹) • a.axis (-t) =
        a.axis (-(t + a.period))
      exact Axial.Uniqueness.inverse_axis_translates _ a.axis a.period hRaw t
    have hRange := axisLift_eq_of_same_generator a l d A hA a.period a.period_pos ht
    have hWall : range A = axisWall a := Axial.Uniqueness.Quotient.range_reverse a.axis
    refine ⟨d, hRange.trans hWall, Or.inr ?_⟩
    rw [hGen, map_inv, l.equivalence.apply_symm_apply]

/-- The original waist gives a literal boundary mark of any intrinsic
piece on whose frontier it lies. Its generator retains the same projection. -/
theorem actualWPPhysicalCut_exists_waistMark (z : ℍ)
    (hFront : axisWall a ⊆ frontier (pieceDomain l.group F z)) :
    ∃ i : BoundaryCutLift l.group F z,
      axisLift l.group i.val.1.val i.val.2 = axisWall a ∧
      (l.equivalence (cutLiftGenerator l.group i.val.1.val i.val.2) = a.deck ∨
        l.equivalence (cutLiftGenerator l.group i.val.1.val i.val.2) = a.deck⁻¹) := by
  obtain ⟨d, hWall, hGen⟩ := actualWPPhysicalCut_exists_waistLift a l
  let i : BoundaryCutLift l.group F z :=
    ⟨(⟨c, Finset.mem_singleton_self c⟩, d), hWall.symm ▸ hFront⟩
  exact ⟨i, hWall, hGen⟩

end WP.V5.GenuineChildCut
