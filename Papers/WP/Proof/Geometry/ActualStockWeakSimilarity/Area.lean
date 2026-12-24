import Papers.WP.Proof.Geometry.ActualStockWeakSimilarity.Similarity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.StockWeakSimilarity
open WP.V5.Stage1.FermiCollar.ClassicalTargets Set MeasureTheory
open scoped ENNReal _root_.Topology

/-- Actual complex multiplication Jacobian, for arbitrary Borel pieces
and arbitrary nonnegative tests. No integrability field is involved. -/
lemma complex_mul_lintegral_image (a:ℂ) (ha:a≠0) {s:Set ℂ} (hs:MeasurableSet s) (g:ℂ→ℝ≥0∞) :
    (∫⁻w in (fun z:ℂ=>a*z) '' s,g w) =
      ∫⁻z in s,ENNReal.ofReal (‖a‖^2)*g (a*z) := by
  let D : ℂ→L[ℝ]ℂ := (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ
  have hd (z:ℂ) : HasFDerivWithinAt (fun w:ℂ=>a*w) D s z := by
    have hfun : (D:ℂ→ℂ)=(fun w:ℂ=>a*w) := by
      funext w
      exact mul_comm w a
    rw [←hfun]
    exact D.hasFDerivAt.hasFDerivWithinAt
  have hdet : D.det=‖a‖^2 := by
    simp [D,ContinuousLinearMap.det,LinearMap.det_restrictScalars,Algebra.norm_complex_eq,
      Complex.normSq_eq_norm_sq]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs (fun z _=>hd z)
    (fun _ _ _ _ h=>mul_left_cancel₀ ha h) g]
  simp only [hdet,abs_of_nonneg (sq_nonneg ‖a‖)]

lemma similarity_image_unit (a:ℂ) (ha:a≠0) : similarity a ha '' WP.V5.Spectral.CuspPointH1.unitDisk=stockDomain a := by
  apply subset_antisymm
  · exact image_subset_iff.mpr (similarity_maps a ha)
  · intro p hp
    exact ⟨(similarity a ha).symm p,similarity_inverse_maps a ha hp,(similarity a ha).apply_symm_apply p⟩

lemma plane_similarity_lintegral_image (a:ℂ) (ha:a≠0) {s:Set Plane} (hs:MeasurableSet s) (g:Plane→ℝ≥0∞) :
    (∫⁻q in similarity a ha '' s,g q) =
      ∫⁻p in s,ENNReal.ofReal (‖a‖^2)*g (similarity a ha p) := by
  let E := Complex.measurableEquivRealProd
  let U := E.symm '' s
  have hU : MeasurableSet U := E.symm.measurableEmbedding.measurableSet_image.mpr hs
  have hT (p:Plane) : E (a*E.symm p)=similarity a ha p := by
    apply E.symm.injective
    rw [E.symm_apply_apply]
    exact (similarity_complex a ha p).symm
  have him : E '' ((fun z:ℂ=>a*z) '' U) = similarity a ha '' s := by
    ext p
    constructor
    · rintro ⟨z,⟨w,⟨q,hq,rfl⟩,rfl⟩,rfl⟩
      exact ⟨q,hq,(hT q).symm⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨a*E.symm q,⟨E.symm q,⟨q,hq,rfl⟩,rfl⟩,hT q⟩
  have hp := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
    E.measurableEmbedding g ((fun z:ℂ=>a*z) '' U)
  rw [him] at hp
  rw [←hp,complex_mul_lintegral_image a ha hU]
  have hh := Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
    E.symm.measurableEmbedding (fun z:ℂ=>ENNReal.ofReal (‖a‖^2)*g (E (a*z))) s
  change (∫⁻z in U,ENNReal.ofReal (‖a‖^2)*g (E (a*z))) = _
  rw [←hh]
  apply setLIntegral_congr_fun hs
  intro p _hp
  dsimp only [Function.comp_apply]
  rw [hT]

/-- Exact original product-area scaling on the actual open disk. -/
theorem similarity_measurePreserving (a:ℂ) (ha:a≠0) :
    MeasurePreserving (similarity a ha)
      (ENNReal.ofReal (‖a‖^2) • ((volume:Measure Plane).restrict WP.V5.Spectral.CuspPointH1.unitDisk))
      (volume.restrict (stockDomain a)) := by
  have hT := (similarity a ha).continuous.measurable
  have hU := WP.V5.Spectral.CuspPointH1.Rebase.unitDisk_open.measurableSet
  refine ⟨hT,?_⟩
  ext t ht
  rw [Measure.map_apply hT ht,Measure.smul_apply,Measure.restrict_apply (hT ht),Measure.restrict_apply ht]
  have h := plane_similarity_lintegral_image a ha ((hT ht).inter hU) (fun _=>1)
  have him : similarity a ha '' (similarity a ha ⁻¹' t ∩ WP.V5.Spectral.CuspPointH1.unitDisk) =
      t ∩ stockDomain a := by
    rw [inter_comm,image_inter_preimage,similarity_image_unit a ha,inter_comm]
  rw [him] at h
  simpa only [mul_one,lintegral_const,Measure.restrict_apply_univ,one_mul,smul_eq_mul] using h.symm
end WP.V5.Spectral.StockWeakSimilarity
