import Papers.WP.Proof.Geometry.ActualGlobalQuotientTrial.ActualGlobalQuotientTrial
import Papers.WP.Proof.Geometry.ActualTrimmedTrialOverlap.ActualQuotientTrialOverlap

/-! The SAME genuinely constructed global quotient L2 trial recovers the
original function on the FULL literal trimmed interior, while retaining all
native weak-H1 bands and the total local energy bound. No overlap premise is
introduced. Global weak-gradient/form assembly remains a separate OWN step. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_global_quotient_L2_trial_with_overlap (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (hu : MemLp u 2 (canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)))
    (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior (actualTrimmedPieceDomain Gamma F z b))
      (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
        (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u) gx gy)
    (hE : domainGradientEnergy (pieceGroup Gamma F z)
      (actualTrimmedPieceDomain Gamma F z b) gx gy < ⊤) :
    let B := ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z))
    let lift := boundaryComponentLift Gamma F hs hd z hz
    let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
    let R := fun k : B => physicalTrimmingRadius (ell k) b
    let e := fun k : B => actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2
    let A := fun k : B => actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2
    let f := fun k : B => (domainPlaneLift (pieceGroup Gamma F z)
      (actualTrimmedPieceDomain Gamma F z b)
      (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u ∘
        moebiusPlane (A k)) ∘ fermiPlane (ell k)
    let base : pieceDomain Gamma F z := ⟨z, subset_closure (mem_cutComponent Gamma F z hz)⟩
    ∃ lo hi : B → ℝ, ∃ v dx dy : B → Plane → ℂ,
      ∃ U : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ,
        MemLp U 2 (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)) ∧
        (∀ k : B, ((e k).symm '' (Icc (lo k) (hi k) ×ˢ (univ : Set ℝ)) ⊆
            pieceDomain Gamma F z) ∧
          ((lo k = 0 ∧ hi k = R k + 1 ∧ ∀ p : Plane, R k < p.1 → v k p = f k p) ∨
            (lo k = -(R k + 1) ∧ hi k = 0 ∧ ∀ p : Plane, p.1 < -R k → v k p = f k p)) ∧
          WeakGradientOn (openCylinder (lo k) (hi k)) (v k) (dx k) (dy k) ∧
          cylinderPeriodic (v k) ∧ MemLp (v k) 2 (modeCellMeasure (lo k) (hi k)) ∧
          Integrable (cylinderWeakPhysicalDensity (ell k) (dx k) (dy k))
            (modeCellMeasure (lo k) (hi k)) ∧
          (∀ p : Plane, p.1 ∈ Icc (lo k) (hi k) →
            U (projection (pieceGroup Gamma F z) (pieceDomain Gamma F z) base
              ((e k).symm p)) = v k p)) ∧
        (∀ p, (∀ k : B, actualTrimmedPieceInclusion Gamma F z b p ∉
            projection (pieceGroup Gamma F z) (pieceDomain Gamma F z) base ''
              ((e k).symm '' (Icc (lo k) (hi k) ×ˢ (univ : Set ℝ)))) →
          U (actualTrimmedPieceInclusion Gamma F z b p) = u p) ∧
        EqOn (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
          (pieceDomain_interior_nonempty Gamma F z hz) U)
          (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
            (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u)
          (planeInterior (actualTrimmedPieceDomain Gamma F z b)) ∧
        ((∑' k : B, ∫ p, cylinderWeakPhysicalDensity (ell k) (dx k) (dy k) p
          ∂modeCellMeasure (lo k) (hi k)) ≤
            3 * (domainGradientEnergy (pieceGroup Gamma F z)
              (actualTrimmedPieceDomain Gamma F z b) gx gy).toReal) ∧
        actualPairedOuterBandBudget Gamma F hs hd z hz b gx gy lo hi dx dy := by
  obtain ⟨lo, hi, v, dx, dy, U, hLp, hAll, hout, hsum, hPair⟩ :=
    actual_global_quotient_L2_trial Gamma F hs hd z hz b hb hsmall u hu gx gy hw hE
  refine ⟨lo, hi, v, dx, dy, U, hLp, hAll, hout, ?_, hsum, hPair⟩
  apply actual_glued_trial_lift_eq_on_trimmed_interior Gamma F hs hd z hz b hb hsmall u U
    lo hi v
  · exact fun k => (hAll k).1
  · exact fun k => (hAll k).2.1
  · exact fun k => (hAll k).2.2.2.2.2.2
  · exact hout

end WP.V5.Stage1.FermiCollar
