import Papers.WP.Proof.Geometry.ActualCuspArea

noncomputable section
open scoped MatrixGroups UpperHalfPlane ENNReal
open Set Topology MeasureTheory

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis
open HyperbolicModel.Axial.AxisClassification

/-- Every actual nonidentity parabolic gives an actual noncompact, finite
positive area cusp cylinder, open embedded in the original surface. All root,
frame and chart data are constructed, and the area is the original area Γ. -/
theorem exists_actual_finite_area_cusp (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1 / 4) :
    ∃ (δ : Γ) (P : SL(2, ℝ)) (q : ℝ) (m : ℕ),
      q ≠ 0 ∧ 0 < m ∧ γ = δ ^ m ∧
      |Matrix.trace (δ : SL(2, ℝ)).val| = 2 ∧
      (∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ δ) ∧
      (inFrame P δ = unipotent q ∨ inFrame P δ = -unipotent q) ∧
      displacementRegion δ e = (fun z : ℍ => P • z) '' horoball q e ∧
      IsOpenEmbedding (fun p : cyclicCusp δ e => cuspInclusion Γ δ p.val) ∧
      Nonempty (cyclicCusp δ e ≃ₜ
        AddCircle q × Ioi (Real.log (|q| / (2 * Real.sinh e)))) ∧
      ¬ CompactSpace (cyclicCusp δ e) ∧
      OrbitSurface.area Γ (cuspInclusion Γ δ '' cyclicCusp δ e) =
        ENNReal.ofReal (2 * Real.sinh e) ∧
      0 < OrbitSurface.area Γ (cuspInclusion Γ δ '' cyclicCusp δ e) ∧
      OrbitSurface.area Γ (cuspInclusion Γ δ '' cyclicCusp δ e) ≠ ⊤ := by
  obtain ⟨δ,P,q,m,hq,hm,hroot,htrace,hprim,hform,hregion,hemb,hcyl,hnc⟩ :=
    exists_actual_embedded_parabolic_cusp Γ γ hγne ht e he hesmall
  have hδne : δ ≠ 1 := by
    intro hh
    exact hγne (by simpa only [hh,one_pow] using hroot)
  have harea := area_cuspInclusion_image Γ δ hδne htrace hprim e he hesmall
  refine ⟨δ,P,q,m,hq,hm,hroot,htrace,hprim,hform,hregion,hemb,hcyl,hnc,harea,?_,?_⟩
  · rw [harea]
    exact ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))
  · rw [harea]
    exact ENNReal.ofReal_ne_top

end WP.Geometry.HyperbolicCusps
