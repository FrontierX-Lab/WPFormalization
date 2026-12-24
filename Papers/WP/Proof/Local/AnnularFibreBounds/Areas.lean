import Papers.WP.Proof.Local.AnnularFibreBounds.Powers

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.AnnularBound
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates WP.Geometry.HyperbolicCusps

/-- The root-height closed boundary is retained; no open-window replacement. -/
def closedCuspStrip (L Y : ℝ) : Set ℍ:={z | z.re∈Ico 0 L ∧ Y≤z.im}

lemma measurable_closedCuspStrip (L Y : ℝ) : MeasurableSet (closedCuspStrip L Y):=
  (measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable).inter
    (measurableSet_Ici.preimage UpperHalfPlane.continuous_im.measurable)

lemma volume_closedCuspStrip (L Y : ℝ) (hY : 0<Y) :
    volume (closedCuspStrip L Y)=ENNReal.ofReal (L/Y) := by
  have he : UpperHalfPlane.coe '' closedCuspStrip L Y=
      Complex.measurableEquivRealProd.symm '' (Ico 0 L ×ˢ Ici Y) := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(w.re,w.im),hw,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨⟨p.1,p.2⟩,hY.trans_le hp.2⟩,hp,rfl⟩
  rw [UpperHalfPlane.volume_eq_lintegral,he,
    ←Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  simp_rw [WP.Geometry.HyperbolicArea.density_eq_ofReal]
  change (∫⁻ p : ℝ×ℝ in Ico 0 L ×ˢ Ici Y,ENNReal.ofReal (1/p.2^2) ∂volume.prod volume)=_
  rw [setLIntegral_prod _ (by fun_prop)]
  have hInt : (∫⁻ y : ℝ in Ici Y,ENNReal.ofReal (1/y^2))=ENNReal.ofReal (1/Y) := by
    rw [←restrict_Ioi_eq_restrict_Ici]
    exact lintegral_inverse_square_height Y hY
  simp only [hInt,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ico,sub_zero]
  rw [←ENNReal.ofReal_mul (by positivity : 0≤1/Y)]
  congr 1
  ring

/-- Unit-Jacobian genuine coordinates give exact strip area, including the
closed transverse edges. There is no funnel-area or core-area assumption. -/
lemma volume_slope_strip (Q L : ℝ) (hQ : 0≤Q) :
    volume {z : ℍ | |z.re/z.im|≤Q ∧ Real.log z.im∈Ico 0 L}=ENNReal.ofReal (2*Q*L) := by
  have he : {z : ℍ | |z.re/z.im|≤Q ∧ Real.log z.im∈Ico 0 L}=
      planeCoordinates.symm '' (Icc (-Q) Q ×ˢ Ico 0 L) := by
    rw [planeCoordinates.symm.image_eq_preimage_symm]
    ext z
    exact and_congr abs_le (Iff.rfl)
  rw [he,volume_image_planeCoordinates_symm (measurableSet_Icc.prod measurableSet_Ico)]
  change (volume.prod volume) (Icc (-Q) Q ×ˢ Ico 0 L)=_
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Ico,sub_zero,sub_neg_eq_add,←two_mul]
  rw [←ENNReal.ofReal_mul (mul_nonneg (by norm_num) hQ)]

end WP.V5.Stage1.AnnularBound
