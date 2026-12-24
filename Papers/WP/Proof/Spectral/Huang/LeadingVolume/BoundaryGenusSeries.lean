import Papers.WP.Proof.Spectral.Huang.LeadingVolume.BoundaryCuspPolynomial
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.ShiftedCuspPolynomialAlgebra
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.BoundaryShiftRemainder
import Papers.WP.Proof.HigherOrder.AsymptoticUniqueness
import Papers.WP.Proof.HigherOrder.RemainderStateBounds

/-! Identify the physical boundary series in the literal inverse genus of
the parent, including its fixed genus offset. -/

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.HigherOrder Finset Filter PowerSeries

def physicalBoundaryGenusSeries (P : PsiTheory) (H p : ℕ) (x : Fin p → ℝ) : Series :=
  complexityShift ((H:ℝ)+(2-(p:ℝ))/2)
    (PowerSeries.rescale (1/2:ℝ) (physicalBoundaryComplexitySeries P p x))

theorem physical_boundary_genus_series_cusp_polynomial
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) (H k : ℕ) (hk : 1 ≤ k)
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) (K : ℕ) :
    SeriesCuspPolynomialThrough
      (fun z => physicalBoundaryGenusSeries P H (z+k) (Fin.append (fun _ => 0) x)) K := by
  have hS := physical_boundary_complexity_series_cusp_polynomial G k hk x hx K
  unfold physicalBoundaryGenusSeries
  have he (z : ℕ) : (H:ℝ)+(2-((z+k:ℕ):ℝ))/2 =
      ((H:ℝ)+(2-(k:ℝ))/2)+(-1/2:ℝ)*z := by push_cast; ring
  simp only [he]
  exact series_cusp_polynomial_affine_shift _ _ _ _
    (series_cusp_polynomial_rescale_const _ _ _ hS)

set_option maxHeartbeats 900000 in
theorem physical_boundary_genus_series_expansion
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) (H p : ℕ) (hp : 1 ≤ p)
    (x : Fin p → ℝ) (hx : ∀ i, 0 ≤ x i) :
    HasInversePowerExpansion (fun i => wpVolume G (i+3) p x / cuspVolume G (i+3) p)
      (fun i => ((i+H+3:ℕ):ℝ))
      (fun j => PowerSeries.coeff j (physicalBoundaryGenusSeries P H p x)) := by
  obtain ⟨C,B,M,hC,hB,_,_,hActual⟩ := actual_boundary_profile_expansion G
  let σ (i : ℕ) : ℝ := (i+H+3:ℕ)
  let c : ℝ := (H:ℝ)+(2-(p:ℝ))/2
  let F := physicalBoundaryComplexitySeries P p x
  let V := PowerSeries.rescale (1/2:ℝ) F
  let W := complexityShift c V
  let u (i : ℕ) := wpVolume G (i+3) p x / cuspVolume G (i+3) p
  change HasInversePowerExpansion u σ (fun j => PowerSeries.coeff j W)
  have hTend : Tendsto σ atTop atTop := by
    have ht := (tendsto_add_atTop_nat H).comp (tendsto_add_atTop_nat 3)
    simpa only [σ,Function.comp_def,Nat.add_right_comm] using tendsto_natCast_atTop_atTop.comp ht
  intro J
  let L := J+1
  let E := ∑ j ∈ range L, |PowerSeries.coeff j V|
  let R := |c|+1
  let A := C*B^L*((p:ℝ)+(M:ℝ)*L)^(2*L)*((2*L).factorial:ℝ)*
    (1+∑ i,x i)^(2*L)*Real.exp ((∑ i,x i)/2)
  have hE : 0 ≤ E := sum_nonneg fun _ _ => abs_nonneg _
  have hR : 1 ≤ R := le_add_of_nonneg_left (abs_nonneg c)
  have hx₀ : 0 ≤ ∑ i,x i := sum_nonneg fun i _ => hx i
  have hA : 0 ≤ A := by unfold A; positivity
  let D := A+E*(8*R)^L
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D+1,by linarith,?_⟩
  apply eventually_atTop.mp
  filter_upwards [hTend.eventually (eventually_ge_atTop (2*|c|))] with i hi
  have hi0 : 0 < σ i := by
    unfold σ
    exact_mod_cast (show 0 < i+H+3 by omega)
  refine ⟨hi0,?_⟩
  let h : ℝ := complexity (i+3) p
  have hEq : h = 2*(σ i-c) := by
    have hh := Nat.sub_add_cancel (show 2 ≤ 2*(i+3)+p by omega)
    have he : (((2*(i+3)+p-2:ℕ):ℝ))+2 =
        2*((i:ℝ)+3)+(p:ℝ) := by exact_mod_cast hh
    unfold h complexity σ c
    push_cast
    linarith only [he]
  have hBig : σ i ≤ h := by rw [hEq]; linarith only [hi,le_abs_self c]
  have hh : 0 < h := hi0.trans_le hBig
  have hRescale : truncationValue V L (1/(σ i-c)) = truncationValue F L (1/h) := by
    unfold truncationValue V
    apply sum_congr rfl
    intro j _
    rw [PowerSeries.coeff_rescale,mul_assoc,mul_left_comm ((1/2:ℝ)^j),← mul_pow,hEq]
    congr 2
    have he : σ i-c ≠ 0 := by linarith only [hEq,hh]
    field_simp
  have hb : |u i-truncationValue F L (1/h)| ≤ A/h^L := by
    have ht := hActual (i+3) p (by unfold Stable; omega) hp x hx L (by unfold L; omega)
    simp only [u,F,physicalBoundaryComplexitySeries,truncationValue_at_inverse,PowerSeries.coeff_mk]
    refine ht.trans_eq ?_
    unfold A h
    ring
  have hb' : |u i-truncationValue V L (1/(σ i-c))| ≤ A/(σ i)^L := by
    rw [hRescale]
    exact hb.trans (div_le_div_of_nonneg_left hA (pow_pos hi0 _) (pow_le_pow_left₀ hi0.le hBig _))
  have hShift := inverse_scale_shift_error V (σ i) c R E hi0
    (le_add_of_nonneg_right zero_le_one) hi hE L (by unfold L; omega) (fun j hj => by
      have hc : |PowerSeries.coeff j V| ≤ E :=
        single_le_sum (f := fun j => |PowerSeries.coeff j V|) (fun _ _ => abs_nonneg _) (mem_range.mpr hj)
      exact hc.trans (le_mul_of_one_le_right hE (one_le_pow₀ hR)))
  have hTot := (abs_sub_le _ _ _).trans (add_le_add hb' hShift)
  rw [← truncationValue_at_inverse]
  exact (hTot.trans_eq (by unfold D; rw [div_pow]; ring)).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

end WP.V5.Spectral.LeadingPantsVolumeProof
