import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.SourceCount
import Papers.WP.Proof.RandomGeometry.GeneralPlanarCutVolumeBound
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.LengthSimplex
import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper

noncomputable section
set_option autoImplicit false
universe u v
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical WP.RandomGeometry WP.V5.DenseGeometry

/-- Product of the SAME actual cut's zero-boundary volume models. -/
def cutCuspVolume {n r : ℕ} (P : PsiTheory) (D : MulticurveCutData n r) : ℝ :=
  ∏ c,volumeModel P (D.genus c) (D.boundaryCount c)

lemma cutCuspVolume_nonneg {n r : ℕ} (P : PsiTheory) (D : MulticurveCutData n r)
    (hb : ∀c,1 ≤ D.boundaryCount c) : 0 ≤ cutCuspVolume P D := by
  exact Finset.prod_nonneg (fun c _ => volumeModel_nonneg_nonempty P _ _ (hb c))

/-- The full actual WP product has ONE exponential edge factor. Every
boundary is used twice, so the two half-exponents produce exp(sum lengths). -/
theorem actual_cut_volume_upper {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {n r : ℕ} (D : MulticurveCutData n r)
    (st : ∀c,Stable (D.genus c) (D.boundaryCount c))
    (hb : ∀c,1 ≤ D.boundaryCount c) (x : Fin r → ℝ) (hx : ∀e,0 ≤ x e) :
    D.volumeProduct G x ≤ Real.exp (∑e,x e)*cutCuspVolume P D := by
  have hvol (c : Fin D.components) :
      wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c) ≤
        Real.exp ((∑j,D.boundaryLengths x c j)/2)*
          volumeModel P (D.genus c) (D.boundaryCount c) := by
    rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (st c)
      (multicurve_boundaryLengths_nonneg D x hx c)]
    exact boundaryVolumeModel_stable_upper P _ _ (st c) (hb c) _
      (multicurve_boundaryLengths_nonneg D x hx c)
  calc
    _ ≤ ∏c,Real.exp ((∑j,D.boundaryLengths x c j)/2)*
        volumeModel P (D.genus c) (D.boundaryCount c) :=
      Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun c _ => hvol c)
    _ = _ := by
      rw [Finset.prod_mul_distrib,multicurve_boundary_exp_product D x]
      rfl

/-- Actual ordered Mirzakhani length integral on the TRUE total-length
simplex, with the physical Jacobian once and the exact (2r)! denominator. -/
theorem actual_cut_simplex_integral_upper {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {n r : ℕ} (D : MulticurveCutData n r)
    (st : ∀c,Stable (D.genus c) (D.boundaryCount c))
    (hb : ∀c,1 ≤ D.boundaryCount c) (hr : 1 ≤ r) (L : ℝ) (hL : 0 ≤ L) :
    (∫⁻x : Fin r → ℝ in {x | ∀e,0 ≤ x e},
      sumLengthTest r L x*ENNReal.ofReal (D.volumeProduct G x)*∏e,ENNReal.ofReal (x e)) ≤
      ENNReal.ofReal (cutCuspVolume P D*Real.exp L*L^(2*r)/((2*r).factorial:ℝ)) := by
  let B : Set (Fin r → ℝ) := {x | (∑e,x e) ≤ L}
  have hB : MeasurableSet B := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hDom : B ∩ {x : Fin r → ℝ | ∀e,0 ≤ x e}=LengthSimplex.simplex r L := by
    ext x
    exact and_comm
  have hRewrite :
      (∫⁻x : Fin r → ℝ in {x | ∀e,0 ≤ x e},
        sumLengthTest r L x*ENNReal.ofReal (D.volumeProduct G x)*∏e,ENNReal.ofReal (x e)) =
      ∫⁻x in LengthSimplex.simplex r L,
        ENNReal.ofReal (D.volumeProduct G x)*∏e,ENNReal.ofReal (x e) := by
    have hp (x : Fin r → ℝ) :
        sumLengthTest r L x*ENNReal.ofReal (D.volumeProduct G x)*∏e,ENNReal.ofReal (x e)=
      B.indicator (fun x => ENNReal.ofReal (D.volumeProduct G x)*∏e,ENNReal.ofReal (x e)) x := by
      simp only [sumLengthTest,Set.indicator_apply,B,Set.mem_ofPred_eq]
      split_ifs <;> simp
    simp_rw [hp]
    rw [lintegral_indicator hB,Measure.restrict_restrict hB,hDom]
  rw [hRewrite]
  let C : ℝ := cutCuspVolume P D
  have hC : 0 ≤ C := cutCuspVolume_nonneg P D hb
  have hi : IntegrableOn (fun x : Fin r → ℝ => C*Real.exp (∑e,x e)*∏e,x e)
      (LengthSimplex.simplex r L) :=
    (show Continuous (fun x : Fin r → ℝ => C*Real.exp (∑e,x e)*∏e,x e) by
      fun_prop).continuousOn.integrableOn_compact (μ:=volume) (LengthSimplex.simplex_compact r L)
  have ha : ∀ᵐx ∂volume.restrict (LengthSimplex.simplex r L),
      x ∈ LengthSimplex.simplex r L := ae_restrict_mem (LengthSimplex.simplex_measurable r L)
  have hn : 0 ≤ᵐ[volume.restrict (LengthSimplex.simplex r L)]
      (fun x : Fin r → ℝ => C*Real.exp (∑e,x e)*∏e,x e) := by
    filter_upwards [ha] with x hx
    exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le)
      (Finset.prod_nonneg (fun e _ => hx.1 e))
  calc
    _ ≤ ∫⁻x in LengthSimplex.simplex r L,
        ENNReal.ofReal (C*Real.exp (∑e,x e)*∏e,x e) := by
      apply lintegral_mono_ae
      filter_upwards [ha] with x hx
      have hVprod : 0 ≤ D.volumeProduct G x :=
        Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
      rw [←ENNReal.ofReal_prod_of_nonneg (fun e _ => hx.1 e)]
      rw [←ENNReal.ofReal_mul hVprod]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right
        ((actual_cut_volume_upper G D st hb x hx.1).trans_eq (mul_comm _ _))
        (Finset.prod_nonneg (fun e _ => hx.1 e))
    _ = ENNReal.ofReal (∫x in LengthSimplex.simplex r L,
        C*Real.exp (∑e,x e)*∏e,x e) := (ofReal_integral_eq_lintegral_ofReal hi hn).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [show (fun x : Fin r → ℝ => C*Real.exp (∑e,x e)*∏e,x e)=
        (fun x => C*(Real.exp (∑e,x e)*∏e,x e)) by funext x;ring,integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (LengthSimplex.weighted_length_bound r hr L hL) hC).trans_eq
        (by dsimp [C];ring)

end WP.V5.CompetingCuts
