import Papers.WP.Proof.RandomGeometry.SphereAnnularFirstMean.Signed

/-! Appendix N.1, equation (N.3). The inverse-length weight on the
original simple-curve catalog cancels the exact Fenchel–Nielsen Jacobian. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal

universe u v w z

namespace WP.V5.Stage1.SphereMean
open WP.External WP.External.HyperbolicPacking WP.Critical
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.SimpleFirstMean WP.V5.AnnularMean

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}

/-- The linear-in-cusp-count density bound also holds at every stable
small index, by compactness of the physical length box at those indices. -/
theorem sphereSimpleDensity_box_bound_all (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ L ∈ Icc (0:ℝ) R,
      sphereSimpleDensity G n L ≤ C := by
  obtain ⟨B,hB,N,hN⟩ := sphereSimpleDensity_uniform_box_bound G R hR
  have hsmall (j : Fin N) : ∃ C : ℝ, ∀ L ∈ Icc (0:ℝ) R,
      sphereSimpleDensity G j L ≤ C := by
    obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
      (sphereSimpleDensity_continuousOn G j R)
    exact ⟨C,fun L hL => hC ⟨L,hL,rfl⟩⟩
  choose C hC using hsmall
  let D : ℝ := ∑ j : Fin N, |C j|
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨B+D,by positivity,?_⟩
  intro n L hL
  by_cases hn : N ≤ n
  · exact (le_abs_self _).trans ((hN n hn L hL).trans (by linarith))
  · let j : Fin N := ⟨n,by omega⟩
    have hj : |C j| ≤ D :=
      Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ j)
    exact (hC j L hL).trans ((le_abs_self _).trans (hj.trans (by linarith)))

private def inverseWaistWeight (L : ℝ) : ℝ := (max L 0)⁻¹

private lemma inverseWaistWeight_measurable : Measurable inverseWaistWeight := by
  unfold inverseWaistWeight
  fun_prop

private lemma inverseWaistWeight_nonneg (L : ℝ) : 0 ≤ inverseWaistWeight L :=
  inv_nonneg.mpr (le_max_right _ _)

private lemma inverse_waist_pairing (n : ℕ) (δ : ℝ) :
    (fun L => inverseWaistWeight L * sphereSimpleKernel G n L * L) =ᵐ[
      volume.restrict (Icc (0:ℝ) δ)] sphereSimpleKernel G n := by
  have hzero : ∀ᵐ L : ℝ ∂volume, L ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hzero] with L hL hL0
  simp only [inverseWaistWeight,max_eq_left hL.1]
  rw [mul_right_comm,inv_mul_cancel₀ hL0,one_mul]

private lemma inverse_waist_kernel_integrable (n : ℕ) (δ : ℝ) :
    IntegrableOn (sphereSimpleKernel G n) (Icc (0:ℝ) δ) := by
  have hc := (sphereKernelPolynomial_continuous (P:=P) n).continuousOn.integrableOn_Icc
    (μ:=volume) (a:=0) (b:=δ)
  exact hc.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
    exact sphereKernelPolynomial_eq_actual G n L hL.1)

variable {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

include MI in
/-- Exact inverse-length integration over the original finite-volume
labelled-sphere WP probability, at every stable cusp count. -/
theorem original_sphere_inverse_waist_mean {n : ℕ} (hn : WP.Stable 0 n) (δ : ℝ) :
    Integrable (fun X : G.Moduli 0 n (fun _ => 0) =>
      simpleSum H X δ (fun L => L⁻¹)) (wpProbability G 0 n) ∧
    (∫ X, simpleSum H X δ (fun L => L⁻¹) ∂wpProbability G 0 n) =
      (cuspVolume G 0 n)⁻¹ * ∫ L in Icc (0:ℝ) δ, sphereSimpleKernel G n L := by
  have hK : IntegrableOn (sphereSimpleKernel G n) (Icc (0:ℝ) δ) := by
    exact inverse_waist_kernel_integrable (G:=G) n δ
  have hJ := inverse_waist_pairing (G:=G) n δ
  have hI : IntegrableOn (fun L => inverseWaistWeight L * sphereSimpleKernel G n L * L)
      (Icc (0:ℝ) δ) := hK.congr hJ.symm
  have hMean := original_simple_nonnegative_mean T MI hn δ inverseWaistWeight
    inverseWaistWeight_measurable inverseWaistWeight_nonneg hI
  have hLen (X : G.Moduli 0 n (fun _ => 0)) :
      simpleSum H X δ inverseWaistWeight = simpleSum H X δ (fun L => L⁻¹) := by
    apply Finset.sum_congr rfl
    intro γ _
    rw [inverseWaistWeight,max_eq_left (H.length_pos γ).le]
  simpa only [hLen,integral_congr_ae hJ] using hMean

variable (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)

include MI W Slices in
/-- Equation (N.3), for the actual simple geodesics of the same native
ambient surface. The constant is chosen before the total cusp count and
before the cutoff throughout the fixed physical box. -/
theorem actual_sphere_inverse_waist_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ δ : ℝ, 0 ≤ δ → δ ≤ R →
      Integrable (fun X : G.Moduli 0 n (fun _ => 0) =>
        actualSimpleSum (A.model 0 n X) δ (fun L => L⁻¹)) (wpProbability G 0 n) ∧
      (∫ X, actualSimpleSum (A.model 0 n X) δ (fun L => L⁻¹) ∂wpProbability G 0 n)
        ≤ C * δ * n := by
  obtain ⟨C,hC,hbound⟩ := sphereSimpleDensity_box_bound_all (G:=G) R hR
  refine ⟨C,hC,?_⟩
  intro n hn δ hδ hδR
  have hs : WP.Stable 0 n := by unfold WP.Stable; omega
  have hv := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 n hs (by omega)
  have hn0 : (0:ℝ) < n := by positivity
  have h11 : (0,n) ≠ (1,1) := by intro he; have := congrArg Prod.fst he; omega
  have h20 : (0,n) ≠ (2,0) := by intro he; have := congrArg Prod.fst he; omega
  obtain ⟨hOld,hMean⟩ := original_sphere_inverse_waist_mean T MI hs δ
  have hLen (X : G.Moduli 0 n (fun _ => 0)) :
      simpleSum H X δ inverseWaistWeight = simpleSum H X δ (fun L => L⁻¹) := by
    apply Finset.sum_congr rfl
    intro γ _
    rw [inverseWaistWeight,max_eq_left (H.length_pos γ).le]
  have hLen' (X : G.Moduli 0 n (fun _ => 0)) :
      actualSimpleSum (A.model 0 n X) δ inverseWaistWeight =
        actualSimpleSum (A.model 0 n X) δ (fun L => L⁻¹) := by
    apply Finset.sum_congr rfl
    intro γ _
    have hγ : 0 ≤ (A.model 0 n X).curves.length γ :=
      ((A.model 0 n X).curves.representative γ).period_pos.le
    rw [inverseWaistWeight,max_eq_left hγ]
  have hActual := actual_nonnegative_simple_mean A hcA T MI W Slices hs h11 h20 δ
    inverseWaistWeight inverseWaistWeight_measurable inverseWaistWeight_nonneg
    (by simpa only [hLen] using hOld)
  simp only [hLen,hLen',hMean] at hActual
  refine ⟨hActual.1,?_⟩
  rw [hActual.2]
  have hu (L : ℝ) (hL : L ∈ Icc (0:ℝ) δ) :
      sphereSimpleKernel G n L ≤ C * n * cuspVolume G 0 n :=
    (div_le_iff₀ hv).mp ((div_le_iff₀ hn0).mp (hbound n L ⟨hL.1,hL.2.trans hδR⟩))
  have hI : IntegrableOn (sphereSimpleKernel G n) (Icc (0:ℝ) δ) := by
    exact inverse_waist_kernel_integrable (G:=G) n δ
  have hint : (∫ L in Icc (0:ℝ) δ, sphereSimpleKernel G n L) ≤
      ∫ _ in Icc (0:ℝ) δ, C * n * cuspVolume G 0 n := by
    apply integral_mono_ae hI (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
    exact hu L hL
  calc
    _ ≤ (cuspVolume G 0 n)⁻¹ *
        ∫ _ in Icc (0:ℝ) δ, C * n * cuspVolume G 0 n :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hv.le)
    _ = _ := by
      rw [setIntegral_const,MeasureTheory.measureReal_def,Real.volume_Icc,sub_zero,
        ENNReal.toReal_ofReal hδ,smul_eq_mul]
      field_simp [hv.ne']

end WP.V5.Stage1.SphereMean
