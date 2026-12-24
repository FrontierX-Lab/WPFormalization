import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SourceCuspResidualProcess
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedActualCompleteFormMinmax
import Papers.WP.Proof.Spectral.Supercritical.PointPrefix.Identity
import Papers.WP.Proof.Spectral.CriticalMatching.ActualSourceNoncompact.SourceCusps

/-! Appendix P.2's finite-puncture genus comparison. The separately stated
classical input is Grigor'yan–Netrusov–Yau [76, Corollary 5.6] for the
positive Radon potential t times the actual surface area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
open Set MeasureTheory Filter
open scoped Classical ENNReal NNReal UpperHalfPlane MatrixGroups Topology InnerProductSpace

namespace WP.V5.DenseGeometry
open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next PartialSpectral
open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.ActualSourceNoncompact WP.V5.Stage1.PruningCapScoreComparison
open WP.V5.Stage1.FermiCollar.ApprovedClassical WP.V5.Stage1.PointPrefix
open WP.Probability WP.V5.DenseSpectral
open WP.V5.DenseShifts WP.V5.DenseCapCount WP.V5.DensePositiveMoments WP.V5.DenseScales
universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)

/-- The finite-puncture conformal genus bound [76, Corollary 5.6], in the
single positive-potential specialization used here. On each actual source,
the complexified compactly supported negative trial space has the stated
dimension. The form domain is the original one, and the actual area and
the full compactification genus are used. -/
def FinitePunctureNegativeFormBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (g n : ℕ) (hs : Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ), 0 < t →
    let Δ := (sourceLift W g n hs X).group
    let _ : DiscreteTopology Δ := sourceLift_discrete W g n hs X
    let _ : IsCancelSMul Δ ℍ := sourceLift_free W g n hs X
    ∃ V : Submodule ℂ (ActualPDE.L2Space Δ), FiniteDimensional ℂ V ∧
      c*t*(ActualPDE.surfaceArea Δ univ).toReal/((g:ℝ)+1) ≤ (Module.finrank ℂ V:ℝ) ∧
      ∀ f ∈ V, f ≠ 0 →
        ActualDualEnergy.energy Δ (hG g n hs X) f < ENNReal.ofReal (t*‖f‖^2)

include hG in
private theorem source_lift_area_exact {g n : ℕ} (hs : Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    (ActualPDE.surfaceArea (sourceLift W g n hs X).group univ).toReal =
      2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)) := by
  have h := lift_area_univ (literalFamily W hG g n hs) X
  change ActualPDE.surfaceArea (sourceLift W g n hs X).group univ = _ at h
  rw [h,B.actualArea,ENNReal.toReal_ofReal]
  have hsR : (2:ℝ) < 2*(g:ℝ)+(n:ℝ) := by exact_mod_cast hs
  exact mul_nonneg (by positivity) (by linarith)

/-- A finite family of strictly negative GNY directions in the literal
form gives positive eigenvalues of the same operator after removing at most
the one-dimensional constant space. -/
theorem source_positive_count_from_finite_puncture_genus
    (hClassical : FinitePunctureNegativeFormBound W hG) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g n : ℕ) (hs : Stable g n) (_hn : 0 < n)
      (X : G.Moduli g n (fun _ => 0)) (t : ℝ), 0 < t → t < 1/4 → ∀ j : ℕ,
      ((j+1:ℕ):ℝ) ≤ c*t*(2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)))/((g:ℝ)+1) →
      (j:ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
        (hG g n hs X) {e | e.val ≤ t} := by
  obtain ⟨c,hc0,hC⟩ := hClassical
  refine ⟨c,hc0,?_⟩
  intro g n hs hn X t ht ht4 j hj
  let Δ := (sourceLift W g n hs X).group
  let _ : DiscreteTopology Δ := sourceLift_discrete W g n hs X
  let _ : IsCancelSMul Δ ℍ := sourceLift_free W g n hs X
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea Δ) := sourceLift_finiteArea W g n hs X
  let h := hG g n hs X
  obtain ⟨V,hV,hdim,henergy⟩ := hC g n hs X t ht
  have hjV : j+1 ≤ Module.finrank ℂ V := by
    rw [source_lift_area_exact W hG hs X] at hdim
    exact_mod_cast hj.trans hdim
  let _ : FiniteDimensional ℂ V := hV
  let ψ := (innerₛₗ ℂ (ActualOperator.oneL2 Δ)).comp V.subtype
  let J : LinearMap.ker ψ →ₗ[ℂ] ActualPDE.L2Space Δ := V.subtype.comp (LinearMap.ker ψ).subtype
  let U : Submodule ℂ (ActualPDE.L2Space Δ) := LinearMap.range J
  have hInj : Function.Injective J :=
    Subtype.val_injective.comp Subtype.val_injective
  have hUV : U ≤ V := by
    rintro u ⟨x,rfl⟩
    exact x.val.property
  let _ : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hUV
  have hU : U ≤ (ActualOperator.laplacian Δ h).kerᗮ := by
    have hzero := ActualOperator.zero_eigenspace_eq_constants Δ h
    have hker : eigenspace (ActualOperator.laplacian Δ h) 0 =
        (ActualOperator.laplacian Δ h).ker := by simp [eigenspace,LinearPMap.ker]
    rw [← hker,hzero]
    rintro f ⟨x,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr x.property
  have hdimU : j ≤ Module.finrank ℂ U := by
    rw [LinearMap.finrank_range_of_inj hInj]
    have hr := LinearMap.finrank_range_add_finrank_ker ψ
    have hbound := Submodule.finrank_mono (le_top : LinearMap.range ψ ≤ ⊤)
    simp only [finrank_top, Module.finrank_self] at hbound
    omega
  have hd : ∀ f ∈ U, ActualDualEnergy.energy Δ h f ≤ ENNReal.ofReal (t*‖f‖^2) := by
    rintro f ⟨x,rfl⟩
    by_cases hz : J x = 0
    · simp only [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,ENNReal.ofReal_zero]
      exact le_of_eq (ActualDualEnergy.energy_zero_of_nonnegative Δ h (ActualOperator.laplacian_nonnegative Δ h))
    · exact (henergy (J x) x.val.property hz).le
  have hnc := actual_source_cusp_not_compact W g n hs X hn
  have hEss : essentialRealSpectrum (ActualOperator.laplacian Δ h) ∩ Iio (1/4:ℝ) = ∅ := by
    rw [(ActualOperator.finite_area_noncompact_spectrum Δ h hnc).2.1,Ici_inter_Iio,Ico_self]
  have hspectrum := actual_complete_form_minmax Δ h (ActualOperator.laplacian_selfAdjoint Δ h)
    (ActualOperator.laplacian_nonnegative Δ h) (1/4) (by norm_num) hEss U inferInstance hU t ht ht4 hd
  rw [actual_lowEnergy_prefix_eq_point Δ h t ht4]
  exact (by exact_mod_cast hdimU : (j:ℝ≥0∞) ≤ Module.finrank ℂ U).trans hspectrum


/-- The original A-scale at the actual saddle, with its fourth-power
normalization suitable for the finite-genus comparison. -/
theorem actual_A_fourth_scale (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => supercriticalScale P g (n g)^4*(g:ℝ)/(n g:ℝ)^3) atTop
      (𝓝 (physicalP^4*denseSLeadingConstant^4)) := by
  have ht := ((actual_scale_quotient_tendsto P n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 2)).pow 4).mul (actual_S_fourth_scale P n hn)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hg hng
  have hS := (dense_parameters_positive P g (n g) hg hng).2.2.2.2
  field_simp [hS.ne']

/-- The finite-puncture comparison with any exact literal readout of the
same scaled physical closed-operator measure. -/
theorem source_finite_puncture_microscopic_fourth_root_count_of_readout
    (Ξ : ∀ g n, G.Moduli g n (fun _ => 0) → PointMeasure ℝ≥0)
    (hΞ : ∀ (g n : ℕ), 1 ≤ g → 2 ≤ n → ∀ (hs : Stable g n)
      (X : G.Moduli g n (fun _ => 0)), (Ξ g n X).toMeasure =
        actualScaledMeasure (literalFamily W hG g n hs) P g n X)
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      ∀ X : G.Moduli g (n g) (fun _ => 0), j ≤
        (Ξ g (n g) X).count ℝ≥0
          (nnrealPrefixWindow (Real.toNNReal
            (C * Real.sqrt (Real.sqrt ((g : ℝ)^3 / (n g : ℝ)))))) := by
  obtain ⟨c,hc0,hCount⟩ := source_positive_count_from_finite_puncture_genus W hG hClassical
  let D := ((j+1:ℕ):ℝ)/(c*(2*Real.pi))
  have hD : 0 < D := by dsimp [D]; positivity
  let K := physicalP^4*denseSLeadingConstant^4+1
  have hK : 0 < K := by dsimp [K]; positivity
  let C := 2 * D * Real.sqrt (Real.sqrt K)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C,hC,?_⟩
  have hlim := actual_A_fourth_scale P n hn
  have hA := hlim.eventually_lt_const (show physicalP^4*denseSLeadingConstant^4<K by dsimp [K]; linarith)
  let t := fun g : ℕ => D*((g:ℝ)+1)/(2*(g:ℝ)-2+(n g:ℝ))
  have hT : ∀ᶠ g in atTop, 0 < t g ∧ t g ≤ 2*D*((g:ℝ)/(n g:ℝ)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hg hng
    have hgR : (1:ℝ) ≤ g := by exact_mod_cast hg
    have hnR : 0 < (n g:ℝ) := by exact_mod_cast (show 0<n g by omega)
    have hDen : 0 < 2*(g:ℝ)-2+(n g:ℝ) := by linarith
    refine ⟨div_pos (mul_pos hD (by positivity)) hDen,?_⟩
    dsimp only [t]
    calc
      _ ≤ D*((g:ℝ)+1)/(n g:ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hnR (by linarith)
      _ ≤ D*(2*(g:ℝ))/(n g:ℝ) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hD.le) hnR.le
      _ = _ := by ring
  have hInv : Tendsto (fun g : ℕ => (g:ℝ)/(n g:ℝ)) atTop (𝓝 0) := by
    apply hn.inv_tendsto_atTop.congr'
    exact Eventually.of_forall fun _ => inv_div _ _
  have hBound := hInv.const_mul (2*D)
  rw [mul_zero] at hBound
  filter_upwards [hA,hT,hBound.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hAg htG hquarter hg hng
  intro X
  have hgR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hnR : (0:ℝ)<n g := by exact_mod_cast (show 0<n g by omega)
  have hs : Stable g (n g) := by unfold Stable; omega
  have ht4 := htG.2.trans_lt hquarter
  have hDen : 0 < 2*(g:ℝ)-2+(n g:ℝ) := by
    have hg1 : (1:ℝ)≤g := by exact_mod_cast hg
    linarith
  have hNorm : ((j+1:ℕ):ℝ) ≤ c*t g*(2*Real.pi*(2*(g:ℝ)-2+(n g:ℝ)))/((g:ℝ)+1) := by
    have hD' : c*(2*Real.pi)*D = ((j+1:ℕ):ℝ) :=
      mul_div_cancel₀ _ (mul_pos hc0 (by positivity)).ne'
    have ht' : t g*(2*(g:ℝ)-2+(n g:ℝ)) = D*((g:ℝ)+1) :=
      div_mul_cancel₀ _ hDen.ne'
    calc
      _ = (c*(2*Real.pi)*D)*((g:ℝ)+1)/((g:ℝ)+1) := by
        rw [hD',mul_div_cancel_right₀ _ (by positivity)]
      _ = c*t g*(2*Real.pi*(2*(g:ℝ)-2+(n g:ℝ)))/((g:ℝ)+1) := by
        rw [show c*t g*(2*Real.pi*(2*(g:ℝ)-2+(n g:ℝ))) =
          c*(2*Real.pi)*(t g*(2*(g:ℝ)-2+(n g:ℝ))) by ring, ht']
        ring
      _ ≤ _ := le_rfl
  have hPhys := hCount g (n g) hs (by omega) X (t g) htG.1 ht4 j hNorm
  let a := supercriticalScale P g (n g)
  have ha : 0 ≤ a := supercriticalScale_nonnegative P g (n g)
  let x := a*((g:ℝ)/(n g:ℝ))
  have hx : 0 ≤ x := mul_nonneg ha (div_nonneg hgR.le hnR.le)
  let ratio := (g : ℝ)^3 / (n g : ℝ)
  have hr : 0 ≤ ratio := by dsimp [ratio]; positivity
  let Q := Real.sqrt (Real.sqrt (K * ratio))
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have heq : x^4 = (a^4 * (g : ℝ)/(n g : ℝ)^3) * ratio := by
    dsimp only [x,ratio]
    field_simp [hnR.ne']
  have hPower : x^4 ≤ K * ratio := by
    rw [heq]
    exact mul_le_mul_of_nonneg_right hAg.le hr
  have hQ4 : Q^4 = K * ratio := by
    dsimp only [Q]
    rw [show (Real.sqrt (Real.sqrt (K*ratio)))^4 = ((Real.sqrt (Real.sqrt (K*ratio)))^2)^2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (mul_nonneg hK.le hr)]
  have hxQ : x ≤ Q := le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) hQ (hQ4 ▸ hPower)
  let M := Real.toNNReal (C * Real.sqrt (Real.sqrt ratio))
  have hM0 : 0 ≤ C * Real.sqrt (Real.sqrt ratio) :=
    mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hM_eq : (M : ℝ) = 2 * D * Q := by
    rw [Real.coe_toNNReal _ hM0]
    dsimp only [C,Q]
    rw [Real.sqrt_mul hK.le, Real.sqrt_mul (Real.sqrt_nonneg K), mul_assoc]
  have hM : a*t g ≤ (M:ℝ) := by
    rw [hM_eq]
    calc
      _ ≤ a*(2*D*((g:ℝ)/(n g:ℝ))) := mul_le_mul_of_nonneg_left htG.2 ha
      _ = 2*D*x := by dsimp only [x]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxQ (by positivity)
  let f := scaleEnergy a ha
  have hf : Measurable f := (measurable_const.mul measurable_subtype_coe).subtype_mk
  have hp : {e : ActualOperator.LowEnergy | e.val ≤ t g} ⊆ f ⁻¹' Iic M := by
    intro e he
    exact (mul_le_mul_of_nonneg_left he ha).trans hM
  have hν : (j:ℝ≥0∞) ≤ (Ξ g (n g) X).toMeasure (Iic M) := by
    rw [hΞ g (n g) hg hng hs X]
    change _ ≤ ((actualLowVariable (literalFamily W hG g (n g) hs) X).map f) (Iic M)
    rw [Measure.map_apply hf measurableSet_Iic]
    exact hPhys.trans (measure_mono hp)
  have hspec := (Ξ g (n g) X).count_spec ℝ≥0 (nnrealPrefixWindow M)
  change (Ξ g (n g) X).toMeasure (Iic M) = _ at hspec
  rw [hspec] at hν
  change j ≤ (Ξ g (n g) X).count ℝ≥0 (nnrealPrefixWindow M)
  exact_mod_cast hν

/-- The same-source finite-puncture estimate at the actual microscopic
scale, keeping the varying fourth-root factor for each genus. -/
theorem source_finite_puncture_microscopic_fourth_root_count
    (Reg : SpectralClassicalRegularity W hG)
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      ∀ X : G.Moduli g (n g) (fun _ => 0), j ≤
        (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0
          (nnrealPrefixWindow (Real.toNNReal
            (C * Real.sqrt (Real.sqrt ((g : ℝ)^3 / (n g : ℝ)))))) :=
  source_finite_puncture_microscopic_fourth_root_count_of_readout W hG
    (sourceDenseSpectrumPointAg W hG Reg)
    (fun g n hg hn hs X => by
      rw [sourceDenseSpectrumPointAg_eq_source W hG Reg g n hg hn X hs,
        actualScaledPoint,packageMeasure_toMeasure]) hClassical n hn j

/-- On samples whose density stays at least a fixed positive multiple of
g cubed, GNY already supplies fixed-order upper tightness at the actual A
scale. This does not use the stronger collapse of Theorem 18.1. -/
theorem source_nonsubcubic_microscopic_bound
    (Reg : SpectralClassicalRegularity W hG)
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (θ : ℝ) (hθ : 0 < θ) (j : ℕ) :
    ∃ M : ℝ≥0, 0 < M ∧ ∀ᶠ g in atTop, θ ≤ (n g:ℝ)/(g:ℝ)^3 →
      ∀ X : G.Moduli g (n g) (fun _ => 0), j ≤
        (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0 (nnrealPrefixWindow M) := by
  obtain ⟨C,hC,hRate⟩ := source_finite_puncture_microscopic_fourth_root_count W hG Reg
    hClassical n hn j
  let M := Real.toNNReal (C * Real.sqrt (Real.sqrt (1/θ)))
  have hM : 0 < M := Real.toNNReal_pos.mpr
    (mul_pos hC (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (one_div_pos.mpr hθ))))
  refine ⟨M,hM,?_⟩
  filter_upwards [hRate,eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g h hg hng
  intro hHigh X
  have hgR : 0 < (g:ℝ) := by exact_mod_cast (show 0<g by omega)
  have hnR : 0 < (n g:ℝ) := by exact_mod_cast (show 0<n g by omega)
  have hRatio : (g:ℝ)^3 / (n g:ℝ) ≤ 1 / θ := by
    have h' := (le_div_iff₀ (pow_pos hgR 3)).mp hHigh
    apply (div_le_div_iff₀ hnR hθ).mpr
    rw [one_mul,mul_comm]
    exact h'
  have hMono : Real.toNNReal (C * Real.sqrt (Real.sqrt ((g:ℝ)^3/(n g:ℝ)))) ≤ M :=
    Real.toNNReal_mono (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hRatio)) hC.le)
  let ξ := sourceDenseSpectrumPointAg W hG Reg g (n g) X
  have hsmall := ξ.count_spec ℝ≥0 (nnrealPrefixWindow
    (Real.toNNReal (C * Real.sqrt (Real.sqrt ((g:ℝ)^3/(n g:ℝ))))))
  have hlarge := ξ.count_spec ℝ≥0 (nnrealPrefixWindow M)
  change ξ.toMeasure (Iic _) = _ at hsmall hlarge
  have hCount : (ξ.count ℝ≥0 (nnrealPrefixWindow
        (Real.toNNReal (C * Real.sqrt (Real.sqrt ((g:ℝ)^3/(n g:ℝ)))))):ℝ≥0∞) ≤
      ξ.count ℝ≥0 (nnrealPrefixWindow M) := by
    rw [←hsmall,←hlarge]
    exact measure_mono (Iic_subset_Iic.mpr hMono)
  exact (h X).trans (by exact_mod_cast hCount)

end WP.V5.DenseGeometry
