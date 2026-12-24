import Papers.WP.Proof.Geometry.ActualCylinderTraceIdentification.C1TraceIdentification

/-! An original trimmed-caller trace is identified with the SAME ambient
C1 function in the actual framed Fermi chart. The chart is required to lie
in the actual trimmed interior; no boundary equality is assumed. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.V5.Task2.CriticalMoving

theorem actual_ambient_Fermi_pullback_value (Gamma : Subgroup SL(2, ℝ))
    (u : OrbitSurface Gamma → ℂ) (A : SL(2, ℝ)) (ell : ℝ) (p : Plane) :
    ((planeLift Gamma u ∘ moebiusPlane A) ∘ fermiPlane ell) p =
      complexConjugatedFermiPullback Gamma u A ell p := by
  change planeLift Gamma u (moebiusPlane A
    ((fermiPoint p.1 (ell * p.2)).re, (fermiPoint p.1 (ell * p.2)).im)) = _
  rw [moebiusPlane_actual]
  exact actual_complex_lift_projection Gamma u (A • fermiPoint p.1 (ell * p.2))

theorem actual_ambient_trimmed_Fermi_traces (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : OrbitSurface Gamma → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Gamma u) UpperHalfPlane.upperHalfPlaneSet)
    (A : SL(2, ℝ)) (ell a : ℝ) (gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (hinside : ∀ p ∈ openCylinder a (a + 1),
      A • fermiPoint p.1 (ell * p.2) ∈ interior (actualTrimmedPieceDomain Gamma F z b))
    (ht : hasCylinderH1Traces a (a + 1)
      ((domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
        (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall)
        (u ∘ closedPieceAmbientMap Gamma F z ∘ actualTrimmedPieceInclusion Gamma F z b)
          ∘ moebiusPlane A) ∘ fermiPlane ell) gx gy qL qR) :
    (qL =ᵐ[circleMeasure] fun theta => complexConjugatedFermiPullback Gamma u A ell (a, theta)) ∧
    (qR =ᵐ[circleMeasure] fun theta =>
      complexConjugatedFermiPullback Gamma u A ell (a + 1, theta)) := by
  apply unit_cylinder_H1_traces_eq_C1 a _ gx gy _ qL qR ht
    (contDiff_complexConjugatedFermiPullback Gamma u hu A ell)
  intro p hp
  have he := actual_ambient_trimmed_domainPlaneLift_eq Gamma F hs hd z hz b hb hsmall u
  dsimp only [Function.comp_apply]
  rw [show fermiPlane ell p =
    ((fermiPoint p.1 (ell * p.2)).re, (fermiPoint p.1 (ell * p.2)).im) from rfl,
    moebiusPlane_actual]
  rw [he ⟨(A • fermiPoint p.1 (ell * p.2)).im_pos, hinside p hp⟩]
  exact actual_complex_lift_projection Gamma u (A • fermiPoint p.1 (ell * p.2))

theorem actual_deck_frame_pullback_eq (Gamma : Subgroup SL(2, ℝ))
    [IsCancelSMul Gamma ℍ] (u : OrbitSurface Gamma → ℂ)
    (c : Classes.Primitive Gamma) (delta : Gamma) :
    complexConjugatedFermiPullback Gamma u (actualCutLiftFrame Gamma c delta)
      (Classes.length Gamma c) =
      fun p => u (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c).symm p)) := by
  funext p
  unfold complexConjugatedFermiPullback
  rw [← actualCutLiftFermiChart_symm_frame, actualCutLiftFermiChart_symm]
  exact congrArg u (OrbitSurface.projection_smul Gamma delta _)

end WP.V5.Stage1.FermiCollar
