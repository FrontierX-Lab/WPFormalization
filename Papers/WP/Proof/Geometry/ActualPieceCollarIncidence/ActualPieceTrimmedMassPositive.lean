import Papers.WP.Proof.Geometry.ActualPieceCollarIncidence.ActualPieceRemovedAreaBound
import Papers.WP.Proof.Geometry.ActualFiniteCutOriginalBordered

/-! The original actual geometric genus/cusp/boundary dictionary and its
Gauss--Bonnet theorem turn the genuine incidence bound into a uniform O(b)
relative mass estimate and strict positivity of EVERY original trimmed piece.
No genus, Euler, boundary count or area formula is supplied as a new field. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (hf : OrbitSurface.area Gamma univ ≠ ⊤)

include hs hd hz hf

theorem actual_piece_boundary_count_le_three_euler :
    Nat.card (ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z))) ≤
      3 * (OriginalBD.borderedGeometry Gamma F z hz hf hs hd).negativeEuler := by
  let B := OriginalBD.borderedGeometry Gamma F z hz hf hs hd
  have he := B.euler_eq
  have hp : 2 < 2 * B.genus + B.cusps + B.boundaries :=
    OriginalBD.geometric_stability Gamma F z hz hf hs hd
  change B.boundaries ≤ 3 * B.negativeEuler
  omega

theorem actual_piece_trimmed_mass_real_lower (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    (1 - 3 * b / Real.pi) *
      (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z) univ).toReal ≤
    (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)
      ((closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b)).toReal := by
  let mu := canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)
  let M := (closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b
  let d := Nat.card (ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z)))
  let N := (OriginalBD.borderedGeometry Gamma F z hz hf hs hd).negativeEuler
  have hfinite : mu univ ≠ ⊤ := (finiteCutQuotientSurface Gamma hf F hs hd z hz).finite_area
  have hM : mu M ≠ ⊤ := ne_top_of_le_ne_top hfinite (measure_mono (subset_univ M))
  have hsum : mu M + (d : ℝ≥0∞) * ENNReal.ofReal (2 * b) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hM, ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) ENNReal.ofReal_ne_top⟩
  have hbound := actual_piece_mass_le_trimmed_plus_boundary_loss Gamma F hs hd z hz b hb hsmall
  have hreal := ENNReal.toReal_mono hsum hbound
  rw [ENNReal.toReal_add hM (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hcount : (d : ℝ) ≤ 3 * (N : ℝ) := by
    exact_mod_cast actual_piece_boundary_count_le_three_euler Gamma F hs hd z hz hf
  have hloss := mul_le_mul_of_nonneg_left hcount (show 0 ≤ 2 * b by positivity)
  have harea : (mu univ).toReal = 2 * Real.pi * (N : ℝ) := by
    have h := (OriginalBD.borderedGeometry Gamma F z hz hf hs hd).gauss_bonnet
    change mu univ = ENNReal.ofReal (2 * Real.pi * (N : ℝ)) at h
    rw [h, ENNReal.toReal_ofReal (by positivity)]
  have heq : (1 - 3 * b / Real.pi) * (mu univ).toReal =
      (mu univ).toReal - 6 * b * (N : ℝ) := by
    rw [harea]
    field_simp
    ring
  rw [heq]
  nlinarith

theorem actual_piece_trimmed_mass_pos (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    0 < canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)
      ((closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b) := by
  have hbhalf : b ≤ 1 / 2 := by
    have hexp : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : (2 * Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := by
      apply (inv_le_inv₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.exp_pos 1))
        (by norm_num : (0 : ℝ) < 2)).mpr
      nlinarith
    simpa only [one_div] using hsmall.trans hinv
  have hfactor : 0 < 1 - 3 * b / Real.pi := by
    apply sub_pos.mpr
    apply (div_lt_one Real.pi_pos).mpr
    linarith [Real.pi_gt_three]
  have hmass : 0 < (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z) univ).toReal :=
    ENNReal.toReal_pos (OriginalBD.original_area_pos Gamma F z hz hf hs hd).ne'
      (finiteCutQuotientSurface Gamma hf F hs hd z hz).finite_area
  have hpos := (mul_pos hfactor hmass).trans_le
    (actual_piece_trimmed_mass_real_lower Gamma F hs hd z hz hf b hb0 hb hsmall)
  exact ENNReal.toReal_pos_iff.mp hpos |>.1

end WP.V5.Stage1.FermiCollar
