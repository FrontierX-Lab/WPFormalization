import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeTuple
import Papers.WP.Proof.Local.WeilPetersson.GeodesicCut
import Papers.WP.Proof.Geometry.ActualFiniteCutPeriodicBoundary

/-! Alignment of the prescribed native singleton cut with its physical primitive waist.
The translation argument follows ActualWPPhysicalCutWaistLift on the native representative. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open Set WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.DisjointCarriers WP.V5.Local.WordMinimum
open scoped UpperHalfPlane MatrixGroups Pointwise

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [IsCancelSMul l.group ℍ] (a : PSLAxis Γ)

local notation "κ" => prescribedNativeTuple Γ l (fun _ : Fin 1 => a) 0

theorem native_axisLift_translated (d : l.group) (A : ℝ → ℍ)
    (hA : Isometry A) (P : ℝ) (hP : 0 < P)
    (hTrans : ∀ t, (cutLiftGenerator l.group κ d : SL(2, ℝ)) • A t = A (t + P)) :
    axisLift l.group κ d = range A := by
  let g : SL(2, ℝ) := cutLiftGenerator l.group κ d
  have hg := Axial.AxisClassification.hyperbolic_of_positive_axis g A hA P hP hTrans
  have hOld := Axial.Uniqueness.range_axis_eq g hg (cutLiftAxis l.group κ d)
    (cutLiftAxis_isometry l.group κ d) (Classes.length l.group κ)
    (Classes.length_pos l.group κ) (cutLiftGenerator_translates l.group κ d)
  have hNew := Axial.Uniqueness.range_axis_eq g hg A hA P hP hTrans
  rw [← cutLiftAxis_range l.group κ d]
  exact hOld.trans hNew.symm

/-- The selected translated real line is the waist itself, with primitive
linear generator projecting to the original deck element or its inverse. -/
theorem singleton_waist_alignment :
    Classes.trace l.group κ = OrbitSurface.projection l.group '' range a.axis ∧
    ∃ d : l.group, axisLift l.group κ d = axisWall a ∧
      (l.equivalence (cutLiftGenerator l.group κ d) = a.deck ∨
        l.equivalence (cutLiftGenerator l.group κ d) = a.deck⁻¹) := by
  refine ⟨?_,?_⟩
  · rw [prescribedNativeTuple,Classes.trace_classOf]
    rfl
  let u := Classes.representative l.group κ
  let v := nativePrimitiveAxis Γ l a
  have hv : v.deck = deckEquiv l.group (l.equivalence.symm a.deck) := rfl
  have hClass : Classes.classOf l.group u = Classes.classOf l.group v :=
    Classes.class_representative l.group κ
  have hRel := (Classes.class_eq_iff l.group u v).mp hClass
  obtain ⟨d, hd | hd⟩ := conjugateOrInverse_pullback l.group hRel
  · have hGen : cutLiftGenerator l.group κ d = l.equivalence.symm a.deck := by
      simpa only [hv, MulEquiv.symm_apply_apply, cutLiftGenerator, u]
        using hd.symm
    have ht (t : ℝ) : (cutLiftGenerator l.group κ d : SL(2, ℝ)) • a.axis t =
        a.axis (t + a.period) := by
      rw [hGen, ← lift_action (Deck Γ) l, l.equivalence.apply_symm_apply, a.translates]
    refine ⟨d, native_axisLift_translated Γ l a d a.axis a.isometry a.period a.period_pos ht, ?_⟩
    exact Or.inl (by rw [hGen, l.equivalence.apply_symm_apply])
  · have hGen : cutLiftGenerator l.group κ d = (l.equivalence.symm a.deck)⁻¹ := by
      have h := congrArg Inv.inv hd
      simp only [hv, MulEquiv.symm_apply_apply, mul_inv_rev,
        inv_inv, cutLiftGenerator, u] at h ⊢
      simpa only [mul_assoc] using h.symm
    let A (t : ℝ) := a.axis (-t)
    have hA : Isometry A := a.isometry.comp (Isometry.of_dist_eq
      (fun s t : ℝ => by simp only [dist_neg_neg]))
    have hRaw (t : ℝ) : ((l.equivalence.symm a.deck : l.group) : SL(2, ℝ)) • a.axis t =
        a.axis (t + a.period) := by
      rw [← lift_action (Deck Γ) l, l.equivalence.apply_symm_apply, a.translates]
    have ht (t : ℝ) : (cutLiftGenerator l.group κ d : SL(2, ℝ)) • A t =
        A (t + a.period) := by
      rw [hGen]
      change (((l.equivalence.symm a.deck : l.group) : SL(2, ℝ))⁻¹) • a.axis (-t) =
        a.axis (-(t + a.period))
      exact Axial.Uniqueness.inverse_axis_translates _ a.axis a.period hRaw t
    have hRange := native_axisLift_translated Γ l a d A hA a.period a.period_pos ht
    have hWall : range A = axisWall a := Axial.Uniqueness.Quotient.range_reverse a.axis
    refine ⟨d, hRange.trans hWall, Or.inr ?_⟩
    rw [hGen, map_inv, l.equivalence.apply_symm_apply]

end WP.V5.GenuineChildCut
