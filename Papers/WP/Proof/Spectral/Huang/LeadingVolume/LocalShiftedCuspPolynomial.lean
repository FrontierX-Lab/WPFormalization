import Papers.WP.Proof.Spectral.Huang.LeadingVolume.BoundaryGenusSeries
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.ScalarCuspPolynomial
import Papers.WP.Proof.HigherOrder.RealInversePowerSeriesProduct
import Papers.WP.Proof.Spectral.Huang.Classical.LocalShiftedVolumeTarget
import Papers.WP.Proof.Spectral.Huang.Classical.NonseparatingVolumeClassical

/-! Polynomiality of the literal local volume coefficients as anonymous cusps vary. -/

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.HigherOrder RetainedProof Finset Filter PowerSeries

private theorem parent_inverse_scale_tendsto (H : ℕ) :
    Tendsto (fun i : ℕ => ((i+H+3:ℕ):ℝ)) atTop atTop := by
  have ht := (tendsto_add_atTop_nat 3).comp (tendsto_add_atTop_nat H)
  simpa only [Function.comp_def] using tendsto_natCast_atTop_atTop.comp ht

private theorem physical_shifted_scalar_genus_series_inverse_expansion
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P) (n H p δ : ℕ)
    (hp : 1 ≤ p) (hDim : p + δ = n + 2 * H) :
    HasInversePowerExpansion
      (fun i => (8*Real.pi^2)^δ*((i+H+3:ℕ):ℝ)^δ*
        (cuspVolume G (i+3) p / cuspVolume G (i+H+3) n))
      (fun i => ((i+H+3:ℕ):ℝ))
      (fun j => PowerSeries.coeff j (physicalShiftedScalarGenusSeries P n H p δ)) := by
  obtain ⟨c,_,hAt⟩ := actual_shifted_scalar_genus_series_expansion G
  intro J
  let R : ℝ := ((c*(J+H+δ+1):ℕ):ℝ)^c*((n:ℝ)+1)
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt R
  refine ⟨R^(J+1)+1,by positivity,N,?_⟩
  intro i hi
  have hGe : R ≤ ((i+H+3:ℕ):ℝ) := hN.le.trans (by exact_mod_cast (show N ≤ i+H+3 by omega))
  have hpos : 0 < ((i+H+3:ℕ):ℝ) := by positivity
  refine ⟨hpos,?_⟩
  have hb := (hAt n H p δ hp hDim J (i+H+3) hGe).2 (J+1) (by omega) le_rfl
  rw [truncationValue_at_inverse,div_pow,show i+H+3-H=i+3 by omega] at hb
  exact hb.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

private def physicalLocalShiftedGenusSeries (P : PsiTheory) (n H δ z k : ℕ) (x : Fin k → ℝ) :
    Series :=
  physicalBoundaryGenusSeries P H (z+k) (carrierBoundaryLengths z x) *
    physicalShiftedScalarGenusSeries P n H (z+k) δ

private theorem physical_local_shifted_genus_series_expansion
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P) (n H δ z k : ℕ)
    (x : Fin k → ℝ) (hp : 1 ≤ z+k) (hDim : z+k+δ=n+2*H) (hx : ∀ i, 0 ≤ x i) :
    HasInversePowerExpansion
      (fun i => (8*Real.pi^2)^δ*((i+H+3:ℕ):ℝ)^δ*localShiftedRatio G n H z k x (i+H+3))
      (fun i => ((i+H+3:ℕ):ℝ))
      (fun j => PowerSeries.coeff j (physicalLocalShiftedGenusSeries P n H δ z k x)) := by
  have hy (i : Fin (z+k)) : 0 ≤ carrierBoundaryLengths z x i := by
    unfold carrierBoundaryLengths
    refine Fin.addCases ?_ ?_ i
    · intro r
      simp only [Fin.append_left,le_rfl]
    · intro r
      simpa only [Fin.append_right] using hx r
  have hb := physical_boundary_genus_series_expansion G H (z+k) hp (carrierBoundaryLengths z x) hy
  have hs := physical_shifted_scalar_genus_series_inverse_expansion G n H (z+k) δ hp hDim
  have ht := has_inverse_power_series_expansion_mul _ _ _ _ _ (parent_inverse_scale_tendsto H) hb hs
  convert ht using 2 <;> try rfl
  rename_i i
  change (8*Real.pi^2)^δ*((i+H+3:ℕ):ℝ)^δ *
      (wpVolume G (i+H+3-H) (z+k) (carrierBoundaryLengths z x)/cuspVolume G (i+H+3) n) = _
  rw [show i+H+3-H=i+3 by omega]
  have hC := (cuspVolume_pos_large_genus G (i+3) (z+k) (by omega)).ne'
  rw [← div_mul_div_cancel₀ (a := wpVolume G (i+3) (z+k) (carrierBoundaryLengths z x))
    (c := cuspVolume G (i+H+3) n) hC]
  ring

private theorem physical_local_shifted_genus_series_polynomial
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P) (H δ a k : ℕ) (hk : 1 ≤ k)
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) (J : ℕ) :
    SeriesCuspPolynomialThrough (fun z => physicalLocalShiftedGenusSeries P (z+a) H δ z k x) J :=
  series_cusp_polynomial_mul _ _ _
    (physical_boundary_genus_series_cusp_polynomial G H k hk x hx J)
    (physical_shifted_scalar_genus_series_cusp_polynomial P H δ a k J)

theorem localShiftedCoefficient_cusp_polynomial
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P) (H δ a k j : ℕ) (x : Fin k → ℝ)
    (hk : 1 ≤ k) (hDim : 2 * H + a = δ + k) (hx : ∀ i, 0 ≤ x i) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ j ∧ ∀ n : ℕ, a ≤ n →
      q.eval (n:ℝ) = localShiftedCoefficient G n H δ (n-a) k x j := by
  obtain ⟨q,hq,he⟩ := physical_local_shifted_genus_series_polynomial G H δ a k hk x hx j j le_rfl
  let T : Polynomial ℝ := Polynomial.X-Polynomial.C (a:ℝ)
  have hT : T.natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le (Polynomial.X : Polynomial ℝ) (Polynomial.C (a:ℝ))).trans
      (max_le (by simp) (by simp))
  refine ⟨q.comp T,Polynomial.natDegree_comp_le.trans ?_,?_⟩
  · exact (Nat.mul_le_mul_left _ hT).trans (by simpa only [mul_one] using hq)
  · intro n hn
    have heval : T.eval (n:ℝ) = ((n-a:ℕ):ℝ) := by
      simp only [T,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,Nat.cast_sub hn]
    have hE := physical_local_shifted_genus_series_expansion G n H δ (n-a) k x (by omega)
      (by omega) hx
    have hId := congrFun (inverseLimitCoefficient_eq_of_expansion _ _ _
      (parent_inverse_scale_tendsto H) hE) j
    rw [Polynomial.eval_comp,heval,he]
    dsimp only
    rw [Nat.sub_add_cancel hn]
    exact hId.symm

private theorem has_inverse_power_expansion_of_tail (f s a : ℕ → ℝ) (k : ℕ)
    (h : HasInversePowerExpansion (fun i => f (i + k)) (fun i => s (i + k)) a) :
    HasInversePowerExpansion f s a := by
  intro J
  obtain ⟨C,hC,N,hN⟩ := h J
  refine ⟨C,hC,N+k,?_⟩
  intro i hi
  simpa only [Nat.sub_add_cancel (show k ≤ i by omega)] using hN (i-k) (by omega)

theorem nonseparatingVolumeCoefficient_cusp_polynomial
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P) (j : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ j ∧ ∀ n : ℕ,
      q.eval (n:ℝ) = nonseparatingVolumeCoefficient G n j x := by
  obtain ⟨q,hq,he⟩ := localShiftedCoefficient_cusp_polynomial G 1 0 0 2 j (fun _ => x)
    (by omega) (by omega) (fun _ => hx)
  refine ⟨q,hq,?_⟩
  intro n
  let f (i : ℕ) := huangNonseparatingKernel G (i+3) n x
  let s (i : ℕ) : ℝ := (i+3:ℕ)
  let a (j : ℕ) := PowerSeries.coeff j (physicalLocalShiftedGenusSeries P n 1 0 n 2 (fun _ => x))
  have hh := physical_local_shifted_genus_series_expansion G n 1 0 n 2 (fun _ => x)
    (by omega) (by omega) (fun _ => hx)
  have hTail : HasInversePowerExpansion (fun i => f (i+1)) (fun i => s (i+1)) a := by
    simpa only [f,s,a,localShiftedRatio,huangNonseparatingKernel,carrierBoundaryLengths,pow_zero,
      one_mul] using hh
  have hE := has_inverse_power_expansion_of_tail f s a 1 hTail
  have ht : Tendsto s atTop atTop := by
    simpa only [s,zero_add,Nat.add_zero] using parent_inverse_scale_tendsto 0
  have hNonsep := congrFun (inverseLimitCoefficient_eq_of_expansion f s a ht hE) j
  have hShift := congrFun (inverseLimitCoefficient_eq_of_expansion _ _ _
    (parent_inverse_scale_tendsto 1) hh) j
  rw [he n (Nat.zero_le n),Nat.sub_zero]
  exact hShift.trans hNonsep.symm

end WP.V5.Spectral.LeadingPantsVolumeProof
