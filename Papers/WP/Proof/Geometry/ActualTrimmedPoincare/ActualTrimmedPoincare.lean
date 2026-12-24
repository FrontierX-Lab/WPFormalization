import Papers.WP.Proof.Geometry.ActualCenteredNativeTrace.ActualNativeCenteredEndpointSum

/-! The original comparison lemma assumes a lower bound gamma for every
GEODESIC caller's Neumann gap. We retain that normal hypothesis in its literal
full-form variational meaning; no inhabitant or gap producer is supplied.
The trimmed estimate is proved from the genuine extension and actual average
variance restriction. No Neumann operator is introduced on the trimmed mask. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

/-- Transparent full-H1 variational meaning of the SAME original Neumann
variance gap. This is only the original lemma's normal spectral hypothesis. -/
def originalNeumannVarianceGap (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma]
    [IsCancelSMul Gamma ℍ] (C : Set ℍ) (hI : (interior C).Nonempty) (gamma : ℝ) : Prop :=
  ∀ (U : Space Gamma C → ℂ) (hU : MemLp U 2 (canonicalArea Gamma C)),
    ENNReal.ofReal gamma * quotientCenteredSquareMass Gamma C U
      (⨍ y, U y ∂canonicalArea Gamma C) ≤ neumannFormEnergy Gamma C hI (hU.toLp U)

/-- The original trimmed-piece variance bound, with the printed factor three. -/
theorem actual_trimmed_poincare_three_from_original_gap (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (gamma : ℝ) (hgamma : 0 < gamma)
    (hgap : originalNeumannVarianceGap (pieceGroup Gamma F z) (pieceDomain Gamma F z)
      (pieceDomain_interior_nonempty Gamma F z hz) gamma)
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (hu : MemLp u 2 (canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)))
    (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior (actualTrimmedPieceDomain Gamma F z b))
      (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
        (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u) gx gy)
    (hE : domainGradientEnergy (pieceGroup Gamma F z)
      (actualTrimmedPieceDomain Gamma F z b) gx gy < ⊤) :
    quotientCenteredSquareMass (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) u
      (⨍ y, u y ∂canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)) ≤
      ENNReal.ofReal (3 / gamma) * domainGradientEnergy (pieceGroup Gamma F z)
        (actualTrimmedPieceDomain Gamma F z b) gx gy := by
  obtain ⟨U, hU, Gx, Gy, hglobal, hEq, hbound, _hfinite⟩ :=
    actual_finite_energy_caller_extension Gamma F hs hd z hz b hb hsmall u hu gx gy hw hE
  have hvariance := actual_trimmed_average_variance_le Gamma hf F hs hd z hz b hb hsmall
    u hu U hU hEq
  have hform : neumannFormEnergy (pieceGroup Gamma F z) (pieceDomain Gamma F z)
      (pieceDomain_interior_nonempty Gamma F z hz) (hU.toLp U) ≤
      domainGradientEnergy (pieceGroup Gamma F z) (pieceDomain Gamma F z) Gx Gy :=
    iInf_le_of_le U (iInf_le_of_le hU (iInf_le_of_le rfl
      (iInf_le_of_le Gx (iInf_le_of_le Gy (iInf_le_of_le hglobal le_rfl)))))
  let V := quotientCenteredSquareMass (pieceGroup Gamma F z)
    (actualTrimmedPieceDomain Gamma F z b) u
      (⨍ y, u y ∂canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b))
  let E := domainGradientEnergy (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) gx gy
  have hscaled : ENNReal.ofReal gamma * V ≤ 3 * E :=
    (mul_le_mul_of_nonneg_left hvariance bot_le).trans
      ((hgap U hU).trans (hform.trans hbound))
  have hG : ENNReal.ofReal gamma ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hgamma)
  calc
    V = (ENNReal.ofReal gamma)⁻¹ * (ENNReal.ofReal gamma * V) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hG ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal gamma)⁻¹ * (3 * E) :=
      mul_le_mul_of_nonneg_left hscaled bot_le
    _ = ENNReal.ofReal (3 / gamma) * E := by
      rw [ENNReal.ofReal_div_of_pos hgamma, div_eq_mul_inv]
      norm_num only [ENNReal.ofReal_ofNat]
      ac_rfl

theorem actual_trimmed_poincare_from_original_gap (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (gamma : ℝ) (hgamma : 0 < gamma)
    (hgap : originalNeumannVarianceGap (pieceGroup Gamma F z) (pieceDomain Gamma F z)
      (pieceDomain_interior_nonempty Gamma F z hz) gamma)
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (hu : MemLp u 2 (canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)))
    (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior (actualTrimmedPieceDomain Gamma F z b))
      (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
        (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u) gx gy)
    (hE : domainGradientEnergy (pieceGroup Gamma F z)
      (actualTrimmedPieceDomain Gamma F z b) gx gy < ⊤) :
    quotientCenteredSquareMass (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) u
      (⨍ y, u y ∂canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)) ≤
      ENNReal.ofReal (4 / gamma) * domainGradientEnergy (pieceGroup Gamma F z)
        (actualTrimmedPieceDomain Gamma F z b) gx gy := by
  apply (actual_trimmed_poincare_three_from_original_gap Gamma hf F hs hd z hz b hb hsmall
    gamma hgamma hgap u hu gx gy hw hE).trans
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by norm_num) hgamma.le)) bot_le

end WP.V5.Stage1.FermiCollar
