import Papers.WP.Proof.Geometry.ActualFermiWeakPullback.ActualFramedFermiWeakPullback

/-! Exact energy equality for the original arbitrary weak covectors on the
actual framed cell. This preserves the entire physical y² and Fermi Jacobian,
with no regularity, energy estimate, or comparison conclusion assumed. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem actual_inverse_framed_weak_piece_energy (A : SL(2, ℝ))
    (s : Set ℍ) (gx gy : Plane → ℂ) :
    actualWeakPieceEnergy ((fun z : ℍ => A • z) '' s) gx gy =
      actualWeakPieceEnergy s (moebiusWeakGradientX A⁻¹ gx gy)
        (moebiusWeakGradientY A⁻¹ gx gy) := by
  have h := actual_framed_weak_piece_energy A⁻¹ ((fun z : ℍ => A • z) '' s) gx gy
  have hs : (fun z : ℍ => A⁻¹ • z) '' ((fun z : ℍ => A • z) '' s) = s := by
    rw [← image_comp]
    simp only [Function.comp_def, inv_smul_smul, image_id']
  rw [hs] at h
  exact h.symm

theorem actual_framed_fermi_pullback_weak_energy (A : SL(2, ℝ))
    (ell lo hi : ℝ) (hell : 0 < ell) (gx gy : Plane → ℂ) :
    actualWeakPieceEnergy ((fun z : ℍ => A • z) '' actualFermiCell ell lo hi) gx gy =
      ∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell
        (framedFermiWeakGradientX A ell gx gy) (framedFermiWeakGradientY A ell gx gy) p)
          ∂modeCellMeasure lo hi := by
  rw [actual_inverse_framed_weak_piece_energy]
  exact actual_fermi_pullback_weak_energy ell lo hi hell
    (moebiusWeakGradientX A⁻¹ gx gy) (moebiusWeakGradientY A⁻¹ gx gy)

theorem actual_framed_fermi_pullback_L2_mass (A : SL(2, ℝ))
    (ell lo hi : ℝ) (hell : 0 < ell) (u : Plane → ℂ) :
    (∫⁻ z in (fun z : ℍ => A • z) '' actualFermiCell ell lo hi,
      ENNReal.ofReal (‖u (z.re, z.im)‖ ^ 2)) =
      ∫⁻ p, ENNReal.ofReal (ell * Real.cosh p.1) *
        ENNReal.ofReal (‖((u ∘ moebiusPlane A) ∘ fermiPlane ell) p‖ ^ 2)
          ∂modeCellMeasure lo hi := by
  have he : MeasurableEmbedding (fun z : ℍ => A • z) :=
    (Homeomorph.smul A).measurableEmbedding
  have hm : MeasurePreserving (fun z : ℍ => A • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ A) volume
  rw [← hm.setLIntegral_comp_emb he]
  unfold actualFermiCell
  rw [← actual_setLIntegral_fermi ell hell]
  unfold physicalFermiArea cylinderCell modeCellMeasure
  rw [restrict_withDensity (measurableSet_Ioo.prod measurableSet_Icc),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by fun_prop) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply lintegral_congr_ae
  filter_upwards with p
  dsimp only [Pi.mul_apply, Function.comp_apply]
  rw [show fermiPlane ell p =
    ((fermiPoint p.1 (ell * p.2)).re, (fermiPoint p.1 (ell * p.2)).im) from rfl,
    moebiusPlane_actual]

end WP.V5.Stage1.FermiCollar
