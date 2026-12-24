import Papers.WP.Proof.Geometry.ActualPieceCollarIncidence.ActualPieceTrimmedMassPositive

/-! The native degree is controlled by the SAME actual trimmed mass. This
is a Gauss--Bonnet/relative-loss consequence, not a supplied degree field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.BoundaryMeanMass
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

variable (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀c∈F,InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z∈cutOpen Gamma F) (hf : OrbitSurface.area Gamma univ≠⊤)
include hs hd hz hf

/-- Under the original small trimming budget, EVERY actual physical
boundary count is at most the actual remaining caller area. -/
theorem actual_native_degree_le_trimmed_mass
    (b : ℝ) (hb0 : 0≤b) (hb : ∀c∈F,Classes.length Gamma c<b)
    (hsmall : b≤(2*Real.exp 1)⁻¹) :
    (Nat.card (ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z))):ℝ)≤
      (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        ((closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b)).toReal := by
  let N:=(OriginalBD.borderedGeometry Gamma F z hz hf hs hd).negativeEuler
  have hN : (0:ℝ)≤(N:ℝ):=Nat.cast_nonneg _
  have hcount : (Nat.card (ConnectedComponents (boundary (pieceGroup Gamma F z)
      (pieceDomain Gamma F z))):ℝ)≤3*(N:ℝ) := by
    exact_mod_cast actual_piece_boundary_count_le_three_euler Gamma F hs hd z hz hf
  have hhalf : b≤1/2 := by
    have he : 1≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have hi : (2*Real.exp 1)⁻¹≤(2:ℝ)⁻¹ := by
      apply (inv_le_inv₀ (mul_pos (by norm_num : (0:ℝ)<2) (Real.exp_pos 1)) (by norm_num : (0:ℝ)<2)).mpr
      nlinarith
    simpa only [one_div] using hsmall.trans hi
  have harea : (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z) univ).toReal=
      2*Real.pi*(N:ℝ) := by
    have hh:=(OriginalBD.borderedGeometry Gamma F z hz hf hs hd).gauss_bonnet
    change canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z) univ=
      ENNReal.ofReal (2*Real.pi*(N:ℝ)) at hh
    rw [hh,ENNReal.toReal_ofReal (by positivity)]
  have hlo:=actual_piece_trimmed_mass_real_lower Gamma F hs hd z hz hf b hb0 hb hsmall
  rw [harea] at hlo
  have heq : (1-3*b/Real.pi)*(2*Real.pi*(N:ℝ))=(2*Real.pi-6*b)*(N:ℝ) := by field_simp;ring
  rw [heq] at hlo
  have hfac : 3≤2*Real.pi-6*b := by linarith [Real.pi_gt_three]
  exact hcount.trans ((mul_le_mul_of_nonneg_right hfac hN).trans hlo)

end WP.V5.Stage1.BoundaryMeanMass
