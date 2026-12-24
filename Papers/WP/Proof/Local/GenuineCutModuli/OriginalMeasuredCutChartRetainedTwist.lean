import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedChildCoordinateReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedRelabelCoordinateFibre
import Papers.WP.Proof.Local.GenuineCutModuli.PhysicalTwistLattice

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open MeasureTheory
open scoped MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.BoundaryRelabelProposal

universe u v w
variable {Ψ : PsiTheory} {WG : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} WG} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)
  {g n r : ℕ} (D : MulticurveCutData n r) (stable : ∀ c, Stable (D.genus c) (D.boundaryCount c))
  {M : Type*} [MeasurableSpace M]
  (E : M ≃ᵐ PositiveFNDomain g n)
  (C : M ≃ᵐ PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D))
  (j : Fin r ↪ Fin (pantsDimension g n)) (U : M → MarkedParameters W D stable)

/-- A scalar physical twist along a retained cuff is exactly addition
in the retained twist coordinate of the same original cut chart. -/
theorem original_measured_cut_chart_apply_retained_twist
    (hLength : ∀ p i, (C p).1.val i = (E p).val.1 (j i))
    (hTwist : ∀ p i, (C p).2.1 i = (E p).val.2 (j i))
    (hChild : ∀ p, (C p).2.2 = actualMarkedChildCoordinates W Slices D stable (U p))
    (hRetained : ∀ p i t,
      actualMarkedChildCoordinates W Slices D stable (U (E.symm (borderedFNTwistCoordinate (j i) p t))) =
        actualMarkedChildCoordinates W Slices D stable (U (E.symm p)))
    (p : M) (i : Fin r) (t : ℝ) :
    C (E.symm (borderedFNTwistCoordinate (j i) (E p) t)) = ((C p).1,(Pi.single i t+(C p).2.1,(C p).2.2)) := by
  let q := E.symm (borderedFNTwistCoordinate (j i) (E p) t)
  change C q = _
  have hq : E q = borderedFNTwistCoordinate (j i) (E p) t := E.apply_symm_apply _
  apply Prod.ext
  · apply Subtype.ext
    funext k
    rw [hLength,hq,hLength]
    rfl
  · apply Prod.ext
    · funext k
      change (C q).2.1 k = (Pi.single i t : Fin r → ℝ) k+(C p).2.1 k
      rw [hTwist,hq,hTwist]
      change (E p).val.2 (j k) + (if j k = j i then t else 0) = _
      by_cases h : k = i
      · subst k
        simp [add_comm]
      · simp [h,j.injective.ne h,Pi.single_eq_of_ne]
    · rw [hChild,hChild]
      have h := hRetained (E p) i t
      rw [E.symm_apply_apply] at h
      exact h

/-- Physical translation by the integer twists along all retained
cuffs projects to the actual period vector in the original cut chart. -/
theorem original_measured_cut_chart_retained_period
    (hLength : ∀ p i, (C p).1.val i = (E p).val.1 (j i))
    (hTwist : ∀ p i, (C p).2.1 i = (E p).val.2 (j i))
    (m : Fin r → ℤ) (p q : M)
    (hPeriod : (E q).val = ((E p).val.1,fun d =>
      (E p).val.2 d + ∑ i : Fin r, if j i = d then (m i : ℝ)*(E p).val.1 (j i) else 0)) :
    (C q).2.1 = physicalTwistPeriodVector (C p).1 m + (C p).2.1 := by
  classical
  funext i
  change (C q).2.1 i = (m i : ℝ)*(C p).1.val i+(C p).2.1 i
  rw [hTwist,hLength,hTwist,hPeriod]
  change (E p).val.2 (j i) + (∑ d : Fin r, if j d = j i then (m d : ℝ)*(E p).val.1 (j d) else 0) =
    (m i : ℝ)*(E p).val.1 (j i)+(E p).val.2 (j i)
  rw [Finset.sum_eq_single i]
  · simp [add_comm]
  · intro d _ h
    simp [j.injective.ne h]
  · simp


end WP.V5.GenuineChildCut
