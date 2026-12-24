import Papers.WP.Proof.Marked.ActualCuspPolynomialHierarchy
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.ShiftedCuspPolynomialAlgebra
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.ShiftedScalarOriginalScale

/-! The canonical normalized scalar volume ratio has the exact polynomial
degree bound in the number of anonymous cusps. -/

noncomputable section
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.HigherOrder PowerSeries Finset

private def scalarCuspGenusFactors (P : PsiTheory) (n H p δ : ℕ) : Series :=
  (∏ i : Fin H, complexityShift ((2-(n:ℝ))/2)
    (PowerSeries.rescale (1/2:ℝ) (formalGenus P 0 (n+2*i.val)))) *
  (∏ i : Fin δ, complexityShift ((2*(H:ℝ)+2-((p+i.val:ℕ):ℝ))/2)
    (PowerSeries.rescale (1/2:ℝ) (formalCusp P 0 (p+i.val)))) *
  (∏ i : Fin δ, (1-C ((2*(H:ℝ)+2-((p+i.val:ℕ):ℝ))/2)*PowerSeries.X)⁻¹)

set_option maxHeartbeats 800000 in
-- The dependent finite products elaborate against the original scalar series.
theorem physicalShiftedScalarGenusSeries_eq_cusp_factors (P : PsiTheory) (n H p δ : ℕ) :
    physicalShiftedScalarGenusSeries P n H p δ = scalarCuspGenusFactors P n H p δ := by
  let s := n+2*H+2
  let m := H+δ+δ
  let a : ℝ := (s:ℝ)/2
  let cH (i : Fin H) : ℝ := if n+2*i.val=0 then 1/(s:ℝ) else (2-(n:ℝ))/(s:ℝ)
  let cB (i : Fin δ) : ℝ := (2*(H:ℝ)+2-((p+i.val:ℕ):ℝ))/(s:ℝ)
  let F₁ (i : Fin H) : Series :=
    if n+2*i.val=0 then
      complexityShift (cH i) (physicalScalarFactorSeries s (physicalClosedHandleSeries P))
    else complexityShift (cH i) (physicalScalarFactorSeries s (formalGenus P 0 (n+2*i.val)))
  let F₂ (i : Fin δ) : Series :=
    complexityShift (cB i) (physicalScalarFactorSeries s (formalCusp P 0 (p+i.val)))
  let F₃ (i : Fin δ) : Series := (1-C (cB i)*PowerSeries.X)⁻¹
  let f := Fin.append (Fin.append F₁ F₂) F₃
  have hs : (0:ℝ) < s := by unfold s; positivity
  have hRescale : a*(s:ℝ)⁻¹ = 1/2 := by unfold a; field_simp
  have hExp : (∏ i ∈ range m, if hi : i < m then f ⟨i,hi⟩ else 1) =
      ∏ i : Fin m,f i := by
    symm
    calc
      _ = ∏ i : Fin m, (if hi : i.val < m then f ⟨i.val,hi⟩ else 1) := by
        apply prod_congr rfl
        intro i _
        simp only [dite_eq_left i.isLt,Fin.eta]
      _ = _ := Fin.prod_univ_eq_prod_range (fun i => if hi : i < m then f ⟨i,hi⟩ else 1) m
  change PowerSeries.rescale a (∏ i ∈ range m, if hi : i < m then f ⟨i,hi⟩ else 1) = _
  rw [hExp,map_prod]
  simp only [m,Fin.prod_univ_add,f,Fin.append_left,Fin.append_right,scalarCuspGenusFactors]
  have hFirst (i : Fin H) :
      PowerSeries.rescale a (F₁ i) =
        complexityShift ((2-(n:ℝ))/2)
          (PowerSeries.rescale (1/2:ℝ) (formalGenus P 0 (n+2*i.val))) := by
    by_cases hi : n+2*i.val=0
    · have hn : n=0 := by omega
      simp only [F₁,cH,ite_eq_left hi,physicalScalarFactorSeries]
      rw [rescale_complexityShift_rescale_cusp,hRescale,physicalClosedHandleSeries_eq_formalGenus]
      have hScale₁ : a*(1/(s:ℝ))=1/2 := by simpa only [one_div] using hRescale
      have hScale₂ :
          PowerSeries.rescale (1/2:ℝ) (complexityShift 1 (formalGenus P 0 0)) =
            complexityShift (1/2) (PowerSeries.rescale (1/2:ℝ) (formalGenus P 0 0)) := by
        simpa only [PowerSeries.rescale_one,RingHom.id_apply,mul_one] using
          rescale_complexityShift_rescale_cusp (1/2:ℝ) 1 1 (formalGenus P 0 0)
      rw [hScale₁,hScale₂,complexityShift_add_cusp,hi,hn,Nat.cast_zero,sub_zero]
      norm_num
    · simp only [F₁,cH,ite_eq_right hi,physicalScalarFactorSeries]
      rw [rescale_complexityShift_rescale_cusp,hRescale]
      congr 1
      unfold a
      field_simp
  have hSecond (i : Fin δ) :
      PowerSeries.rescale a (F₂ i) =
        complexityShift ((2*(H:ℝ)+2-((p+i.val:ℕ):ℝ))/2)
          (PowerSeries.rescale (1/2:ℝ) (formalCusp P 0 (p+i.val))) := by
    simp only [F₂,cB,physicalScalarFactorSeries]
    rw [rescale_complexityShift_rescale_cusp,hRescale]
    congr 1
    unfold a
    field_simp
  have hThird (i : Fin δ) :
      PowerSeries.rescale a (F₃ i) =
        (1-C ((2*(H:ℝ)+2-((p+i.val:ℕ):ℝ))/2)*PowerSeries.X)⁻¹ := by
    simp only [F₃,cB,rescale_inverse_linear_cusp]
    have he : a*((2*(H:ℝ)+2-((p+i.val:ℕ):ℝ))/(s:ℝ)) =
        (2*(H:ℝ)+2-((p+i.val:ℕ):ℝ))/2 := by unfold a; field_simp
    rw [he]
  simp only [hFirst,hSecond,hThird]

theorem physical_shifted_scalar_genus_series_cusp_polynomial (P : PsiTheory)
    (H δ a k K : ℕ) :
    SeriesCuspPolynomialThrough
      (fun n => physicalShiftedScalarGenusSeries P (n+a) H (n+k) δ) K := by
  have hY : (0:ℝ) ∈ Set.Icc 0 y₀ := ⟨le_rfl,y₀_pos.le⟩
  obtain ⟨_,hC,hG⟩ := actual_formal_cusp_polynomial_hierarchy P 0 hY K
  have hFirst (i : Fin H) : SeriesCuspPolynomialThrough
      (fun n => complexityShift ((2-((n+a:ℕ):ℝ))/2)
        (PowerSeries.rescale (1/2:ℝ) (formalGenus P 0 ((n+a)+2*i.val)))) K := by
    have he (n : ℕ) : (2-((n+a:ℕ):ℝ))/2=(2-(a:ℝ))/2+(-1/2:ℝ)*n := by push_cast; ring
    simp only [he,Nat.add_assoc]
    exact series_cusp_polynomial_affine_shift _ K _ _
      (series_cusp_polynomial_rescale_const _ K _
        (series_cusp_polynomial_add_markings _ (a+2*i.val) K hG))
  have he (i : Fin δ) (n : ℕ) : (2*(H:ℝ)+2-(((n+k)+i.val:ℕ):ℝ))/2 =
      (2*(H:ℝ)+2-((k+i.val:ℕ):ℝ))/2+(-1/2:ℝ)*n := by push_cast; ring
  have hSecond (i : Fin δ) : SeriesCuspPolynomialThrough
      (fun n => complexityShift ((2*(H:ℝ)+2-(((n+k)+i.val:ℕ):ℝ))/2)
        (PowerSeries.rescale (1/2:ℝ) (formalCusp P 0 ((n+k)+i.val)))) K := by
    simp only [he]
    simpa only [Nat.add_assoc] using series_cusp_polynomial_affine_shift
      (fun n => PowerSeries.rescale (1/2:ℝ) (formalCusp P 0 (n+(k+i.val)))) K
      ((2*(H:ℝ)+2-((k+i.val:ℕ):ℝ))/2) (-1/2)
      (series_cusp_polynomial_rescale_const (fun n => formalCusp P 0 (n+(k+i.val))) K (1/2)
        (series_cusp_polynomial_add_markings (fun n => formalCusp P 0 n) (k+i.val) K hC))
  have hThird (i : Fin δ) : SeriesCuspPolynomialThrough
      (fun n => (1-C ((2*(H:ℝ)+2-(((n+k)+i.val:ℕ):ℝ))/2)*PowerSeries.X)⁻¹) K := by
    simp only [he]
    exact series_cusp_polynomial_inverse_affine _ _ _
  simp only [physicalShiftedScalarGenusSeries_eq_cusp_factors,scalarCuspGenusFactors]
  exact series_cusp_polynomial_mul _ _ K
    (series_cusp_polynomial_mul _ _ K
      (series_cusp_polynomial_product univ _ K (fun i _ => hFirst i))
      (series_cusp_polynomial_product univ _ K (fun i _ => hSecond i)))
    (series_cusp_polynomial_product univ _ K (fun i _ => hThird i))

end WP.V5.Spectral.LeadingPantsVolumeProof
