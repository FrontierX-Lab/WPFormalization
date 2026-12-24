import Papers.WP.Proof.Geometry.ActualGlobalTrialEnergy.ActualFiniteEnergyExtension
import Papers.WP.Proof.Spectral.ActualFiniteCutNeumann

/-! The actual full-H1 Neumann operator on the SAME original geodesic-boundary
caller consumes the genuine finite-energy extension. The operator is chosen
before every trimmed input. This asserts no Neumann realization for the
nongeodesic trimmed domain, and no essential gap or surface-star comparison. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_finite_cut_neumann_trial (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    ∃ A : DomainL2 (pieceGroup Gamma F z) (pieceDomain Gamma F z) →ₗ.[ℂ]
        DomainL2 (pieceGroup Gamma F z) (pieceDomain Gamma F z),
      IsSelfAdjoint A ∧
      (∀ v : A.domain, 0 ≤ (inner ℂ
        (v : DomainL2 (pieceGroup Gamma F z) (pieceDomain Gamma F z)) (A v)).re) ∧
      (∀ v : DomainL2 (pieceGroup Gamma F z) (pieceDomain Gamma F z),
        domainOperatorEnergy (pieceGroup Gamma F z) (pieceDomain Gamma F z) A v =
          neumannFormEnergy (pieceGroup Gamma F z) (pieceDomain Gamma F z)
            (pieceDomain_interior_nonempty Gamma F z hz) v) ∧
      ∀ (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
        (_hu : MemLp u 2
          (canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)))
        (gx gy : Plane → ℂ)
        (_hw : WeakGradientOn (planeInterior (actualTrimmedPieceDomain Gamma F z b))
          (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
            (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u) gx gy)
        (_hE : domainGradientEnergy (pieceGroup Gamma F z)
          (actualTrimmedPieceDomain Gamma F z b) gx gy < ⊤),
        ∃ (U : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ)
          (hU : MemLp U 2 (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z))),
          EqOn (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
            (pieceDomain_interior_nonempty Gamma F z hz) U)
            (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
              (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u)
            (planeInterior (actualTrimmedPieceDomain Gamma F z b)) ∧
          domainOperatorEnergy (pieceGroup Gamma F z) (pieceDomain Gamma F z) A (hU.toLp U) ≤
            3 * domainGradientEnergy (pieceGroup Gamma F z)
              (actualTrimmedPieceDomain Gamma F z b) gx gy ∧
          domainOperatorEnergy (pieceGroup Gamma F z) (pieceDomain Gamma F z)
            A (hU.toLp U) < ⊤ := by
  obtain ⟨A, hself, hnonneg, hform, _hker, _hconst⟩ :=
    actual_finite_cut_neumann_with_constants Gamma hf F hs hd z hz
  refine ⟨A, hself, hnonneg, hform, ?_⟩
  intro u hu gx gy hw hE
  obtain ⟨U, hU, Gx, Gy, hglobal, hEq, hbound, hfinite⟩ :=
    actual_finite_energy_caller_extension Gamma F hs hd z hz b hb hsmall u hu gx gy hw hE
  have hformle : domainOperatorEnergy (pieceGroup Gamma F z) (pieceDomain Gamma F z)
      A (hU.toLp U) ≤ domainGradientEnergy (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        Gx Gy := by
    rw [hform]
    exact iInf_le_of_le U (iInf_le_of_le hU (iInf_le_of_le rfl
      (iInf_le_of_le Gx (iInf_le_of_le Gy (iInf_le_of_le hglobal le_rfl)))))
  exact ⟨U, hU, hEq, hformle.trans hbound, lt_of_le_of_lt hformle hfinite⟩

end WP.V5.Stage1.FermiCollar
