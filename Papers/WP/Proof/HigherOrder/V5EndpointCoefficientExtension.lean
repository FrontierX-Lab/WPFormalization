import Papers.WP.Proof.HigherOrder.V5CriticalGaussianCoefficients
import Papers.WP.Proof.HigherOrder.V5ComplexFamilyBounds
import Papers.WP.Proof.HigherOrder.V5MatchedOriginPoissonData
import Papers.WP.Proof.Volumes.CriticalCoefficientGevrey
import Papers.WP.Proof.HigherOrder.OriginCoefficientExtension

/-! The original extraction coefficients have genuine G1 holomorphic families
at both endpoints. The critical value is the original limUnder and the origin
value is the original marked coefficient. Actual raw traces identify both. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.Analysis.V5
lemma critical_raw_coefficient_gevrey_one_extension
    (d:CriticalGaussianCoordinateData) (P:PsiTheory) (p:ℕ) (hp:1≤p)
    (Ω : Set ℂ) (f : ℕ → ℂ → ℂ) (C0 B0 : ℝ)
    (hΩ : IsOpen Ω) (hcover : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ω)
    (hC0 : 0 < C0) (hB0 : 0 < B0) (hf : ∀ j, AnalyticOnNhd ℂ (f j) Ω)
    (hrest : ∀ j Y, Y ∈ Icc (0:ℝ) y₀ → f j (Y:ℂ) = (HigherOrder.markedCoefficient P p j Y:ℂ))
    (hbound : ∀ j z, z ∈ Ω → ‖f j z‖ ≤ C0*B0^j*(j.factorial:ℝ)) :
    ∃(F:ℕ→ℂ→ℂ)(R C B:ℝ),0<R ∧ R<y₀ ∧ 0<C ∧ 0<B ∧
      (∀j,AnalyticOnNhd ℂ (F j) (Metric.closedBall 0 R)) ∧
      (∀j z,‖z‖≤R→‖F j z‖≤C*B^j*(j.factorial:ℝ)) ∧
      (∀δ∈Ioo (0:ℝ) R,∀j,F j (δ:ℂ)=(HigherOrder.rawExtractedCoefficient P p j (y₀-δ):ℂ)) ∧
      (∀j,F j 0=(HigherOrder.criticalExtractedCoefficient P p j:ℂ)) ∧
      ∀z:ℂ,‖z‖≤R→F 0 z=1 := by
  obtain ⟨Q,ρ,Cg,hQ,hQ0,hQphys,hρ,hCg,hDiff,hBd,hGa,hGb,hG0⟩ :=
    critical_gaussian_model_coefficient_family_gevrey_one d P p hp Ω f C0 B0
      hΩ hcover hC0 hB0 hf hrest hbound
  let Ba : ℝ := B0
  have hBa : 0 < Ba := hB0
  let G:ℕ→ℂ→ℂ:=fun j δ=>gaussianModelCoefficient (fun s u=>d.modelAmplitude Q p f s (δ,u)) j
  let Bg:ℝ:=2*max Ba (2/ρ^2)
  have hBg:0<Bg:=mul_pos (by norm_num) (hBa.trans_le (le_max_left _ _))
  obtain ⟨Rm,hRm,hRmy,hRaw⟩:=d.original_raw_coefficients_eq_critical_model P p hp Q f Ω hΩ
    (hcover _ ⟨y₀_pos.le,le_rfl⟩) hQ hQ0 hQphys hf hrest
  obtain ⟨Rt,hRt,hRty,hTa,hTr⟩:=d.kernel.inversePsiUnit_common_bound
  obtain ⟨Cp,Bp,hCp,hBp,hcb⟩:=GevreyOneAsymptotic.coeff_bound
    (fun x=>(poissonNormalizer x)⁻¹) (HigherOrder.poissonStirlingSeries⁻¹) poissonNormalizer_inv_gevrey_one
  let R:ℝ:=min ρ (min Rt Rm)/2
  have hR:0<R:=half_pos (lt_min hρ (lt_min hRt hRm))
  have hRρ:R<ρ:=(half_lt_self (lt_min hρ (lt_min hRt hRm))).trans_le (min_le_left _ _)
  have hRRt:R<Rt:=(half_lt_self (lt_min hρ (lt_min hRt hRm))).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hRRm:R<Rm:=(half_lt_self (lt_min hρ (lt_min hRt hRm))).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hRy:R<y₀:=hRRm.trans hRmy
  let c:ℕ→ℝ:=fun j=>PowerSeries.coeff j (HigherOrder.poissonStirlingSeries⁻¹)
  let F:ℕ→ℂ→ℂ:=scaledSeriesConvolution G c d.kernel.inversePsiUnit
  let B:ℝ:=2*max Bg (Bp*1)
  have hB:0<B:=mul_pos (by norm_num) (hBg.trans_le (le_max_left _ _))
  have hGaR:∀j,AnalyticOnNhd ℂ (G j) (Metric.closedBall 0 R) := by
    intro j z hz
    have hn:‖z‖≤R:=by simpa only[Metric.mem_closedBall,dist_zero_right] using hz
    exact hGa j z (by simpa only[Metric.mem_ball,dist_zero_right] using hn.trans_lt hRρ)
  have hTaR:AnalyticOnNhd ℂ d.kernel.inversePsiUnit (Metric.closedBall 0 R) := by
    intro z hz
    exact (hTa z ((show ‖z‖≤R from by simpa only[Metric.mem_closedBall,dist_zero_right] using hz).trans hRRt.le)).1
  have hFa:∀j,AnalyticOnNhd ℂ (F j) (Metric.closedBall 0 R):=
    fun j=>scaledSeriesConvolution_analyticOnNhd G c d.kernel.inversePsiUnit _ hGaR hTaR j
  have hFb(j:ℕ)(z:ℂ)(hz:‖z‖≤R):‖F j z‖≤(Cg*Cp)*B^j*(j.factorial:ℝ) := by
    exact scaledSeriesConvolution_gevrey_one_bound G c d.kernel.inversePsiUnit Cg Bg Cp Bp 1 hCg.le hBg.le
      hCp.le hBp.le zero_le_one z (fun i=>hGb i z (hz.trans_lt hRρ)) hcb (hTa z (hz.trans hRRt.le)).2 j
  have htrace(δ:ℝ)(hδ:δ∈Ioo (0:ℝ) R)(j:ℕ):F j (δ:ℂ)=(HigherOrder.rawExtractedCoefficient P p j (y₀-δ):ℂ) := by
    have hδm:δ∈Ioo (0:ℝ) Rm:=⟨hδ.1,hδ.2.trans hRRm⟩
    have hδt:δ∈Ioo (0:ℝ) Rt:=⟨hδ.1,hδ.2.trans hRRt⟩
    have he:=(hRaw δ hδm j).2
    dsimp only[F,scaledSeriesConvolution,c]
    rw[hTr δ hδt]
    rw[he]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only[G]
    push_cast
    rw[div_pow,one_pow]
    ring
  have hend(j:ℕ):F j 0=(HigherOrder.criticalExtractedCoefficient P p j:ℂ) := by
    exact criticalExtractedCoefficient_eq_of_delta_extension P p j (F j) R hR
      (hFa j 0 (Metric.mem_closedBall_self hR.le)).continuousAt (fun δ hδ=>htrace δ hδ j)
  refine ⟨F,R,Cg*Cp,B,hR,hRy,mul_pos hCg hCp,hB,hFa,hFb,htrace,hend,?_⟩
  intro z hz
  have hg:G 0 z=1:=hG0 z (hz.trans_lt hRρ)
  dsimp only[F,scaledSeriesConvolution]
  simp only[Nat.zero_add,Finset.range_one,Finset.sum_singleton,Nat.sub_zero,pow_zero,mul_one,c]
  rw[hg]
  simp[PowerSeries.coeff_zero_eq_constantCoeff]
end WP.Analysis.V5
namespace WP.HigherOrder.V5
lemma originExtractedCoefficientFamily_parameter_gevrey_one_extension (P:PsiTheory) (p:ℕ)
    (S Bc:ℂ→ℂ) (L:ℕ→ℂ→ℂ) (Z:ℂ × ℂ → ℂ) (ν₀ C B:ℝ)
    (hν₀:0<ν₀) (hS:AnalyticAt ℂ S 0)
    (hSr:∀ᶠt:ℝ in 𝓝 0,0≤t→S (t:ℂ)=(extractionS t:ℂ))
    (hcoef:∀n,AnalyticOnNhd ℂ (normalizedPoissonFamilyCoefficient (fun j=>originPoissonAmplitude P p j Bc L Z) n)
        (Metric.ball 0 ν₀)∧∀ν:ℂ,‖ν‖<ν₀→
        ‖normalizedPoissonFamilyCoefficient (fun j=>originPoissonAmplitude P p j Bc L Z) n ν‖≤C*B^n*(n.factorial:ℝ))
    (hzero:∀n,normalizedPoissonFamilyCoefficient (fun j=>originPoissonAmplitude P p j Bc L Z) n 0=
      (markedCoefficient P p n 0:ℂ)):
    ∃η:ℝ,0<η∧η<y₀∧
      (∀z:ℂ,‖z‖≤η→‖originPoissonParameter S z‖<ν₀)∧
      (∀n,AnalyticOnNhd ℂ (originExtractedCoefficientFamily P p S Bc L Z n) (Metric.ball 0 η)∧
        ∀z:ℂ,‖z‖≤η→‖originExtractedCoefficientFamily P p S Bc L Z n z‖≤C*B^n*(n.factorial:ℝ))∧
      (∀n,originExtractedCoefficientFamily P p S Bc L Z n 0=(markedCoefficient P p n 0:ℂ))∧
      ∀n Y,Y∈Icc (0:ℝ) η→ originExtractedCoefficientFamily P p S Bc L Z n (Y:ℂ)=
        normalizedPoissonFamilyCoefficient (fun j=>originPoissonAmplitude P p j Bc L Z) n (((density Y/2:ℝ):ℂ)):=by
  have hμ:=originPoissonParameter_analyticAt_zero S hS
  have hμn:∀ᶠz:ℂ in 𝓝 0,‖originPoissonParameter S z‖<ν₀:=
    hμ.continuousAt.norm.tendsto.eventually (eventually_lt_nhds (by rw[originPoissonParameter_zero,norm_zero];exact hν₀))
  obtain ⟨r,hr,hlocal⟩:=Metric.eventually_nhds_iff.mp (hμ.eventually_analyticAt.and hμn)
  obtain ⟨s,hs,hreal⟩:=Metric.eventually_nhds_iff.mp (originPoissonParameter_real_germ S hS hSr)
  let η:ℝ:=min (r/2) (min (s/2) (y₀/2))
  have hη:0<η:=lt_min (half_pos hr) (lt_min (half_pos hs) (half_pos y₀_pos))
  have hηr:η<r:=(min_le_left _ _).trans_lt (half_lt_self hr)
  have hηs:η<s:=((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hs)
  have hηy:η<y₀:=((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self y₀_pos)
  have hpoint(z:ℂ) (hz:‖z‖≤η):AnalyticAt ℂ (originPoissonParameter S) z∧‖originPoissonParameter S z‖<ν₀:=
    hlocal (by simpa only[dist_zero_right] using hz.trans_lt hηr)
  refine ⟨η,hη,hηy,(fun z hz=>(hpoint z hz).2),?_,?_,?_⟩
  · intro n
    constructor
    · intro z hz
      have hzn:‖z‖≤η:=(show ‖z‖<η by simpa only[Metric.mem_ball,dist_zero_right] using hz).le
      have hp:=hpoint z hzn
      exact ((hcoef n).1 _ (by simpa only[Metric.mem_ball,dist_zero_right] using hp.2)).comp hp.1
    · intro z hz
      exact (hcoef n).2 _ (hpoint z hz).2
  · intro n
    exact (congrArg (normalizedPoissonFamilyCoefficient (fun j=>originPoissonAmplitude P p j Bc L Z) n)
      (originPoissonParameter_zero S)).trans (hzero n)
  · intro n Y hY
    have he:=hreal (show dist Y 0<s by rw[Real.dist_eq,sub_zero,abs_of_nonneg hY.1];exact hY.2.trans_lt hηs)
      ⟨hY.1,hY.2.trans hηy.le⟩
    unfold originExtractedCoefficientFamily
    rw[he]

lemma origin_coefficient_gevrey_one_extension (P:PsiTheory)(p:ℕ)(hp:1≤p)
    (Ω:Set ℂ)(L:ℕ→ℂ→ℂ)(C B:ℝ)
    (hΩ:IsOpen Ω)(hcover:∀Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈Ω)
    (hC:0<C)(hB:0<B)(hLa:∀j,AnalyticOnNhd ℂ (L j) Ω)(hL0:∀z,L 0 z=1)
    (hLr:∀j Y,Y∈Icc (0:ℝ) y₀→L j (Y:ℂ)=(markedCoefficient P p j Y:ℂ))
    (hLb:∀j z,z∈Ω→‖L j z‖≤C*B^j*(j.factorial:ℝ)):
    ∃(AC:ℕ→ℂ→ℂ)(η E D:ℝ),0<η ∧ η<y₀ ∧ 0<E ∧ 0<D ∧
      (∀j,AnalyticOnNhd ℂ (AC j) (Metric.ball 0 η) ∧
        ∀z:ℂ,‖z‖≤η→‖AC j z‖≤E*D^j*(j.factorial:ℝ)) ∧
      (∀j,AC j 0=(markedCoefficient P p j 0:ℂ)) ∧
      (∀j Y,Y∈Icc (0:ℝ) η→AC j (Y:ℂ)=(extractedCoefficient P p j Y:ℂ)) ∧
      (∀j,ContinuousOn (extractedCoefficient P p j) (Icc (0:ℝ) η)) ∧
      ∀j,Tendsto (rawExtractedCoefficient P p j) (𝓝[>] (0:ℝ)) (𝓝 (markedCoefficient P p j 0)):=by
  obtain ⟨S,Bc,Z,δ,E,D,hδ,hE,hD,hS,hS0,hSd,hBc0,hBc,hSr,hBr,hcoef,hzero,hrawν,herror⟩ :=
    matched_origin_poisson_data_gevrey_one P p hp Ω L C B hΩ hcover hC hB hLa hL0 hLr hLb
  obtain ⟨η0,hη0,hη0y,hparam,hfamily,hAC0,htrace⟩:=
    originExtractedCoefficientFamily_parameter_gevrey_one_extension P p S Bc L Z δ E D hδ hS hSr hcoef hzero
  let AC:ℕ→ℂ→ℂ:=originExtractedCoefficientFamily P p S Bc L Z
  have hμ:Tendsto (fun Y:ℝ=>density Y/2) (𝓝 0) (𝓝 (0:ℝ)):=by
    have hd:ContinuousAt (fun Y:ℝ=>density Y/2) 0:=
      ((WP.Analysis.density_analyticAt_interior 0 ⟨le_rfl,y₀_pos⟩).continuousAt).div_const 2
    simpa only[density_zero_value,zero_div] using hd.tendsto
  obtain ⟨r,hr,hbound⟩:=Metric.eventually_nhds_iff.mp (hμ.eventually (eventually_lt_nhds hδ))
  let η:ℝ:=min η0 (r/2)
  have hη:0<η:=lt_min hη0 (half_pos hr)
  have hηη:η≤η0:=min_le_left _ _
  have hηr:η<r:=(min_le_right _ _).trans_lt (half_lt_self hr)
  have hηy:η<y₀:=hηη.trans_lt hη0y
  have hraw:∀j Y,Y∈Ioo (0:ℝ) η→AC j (Y:ℂ)=(rawExtractedCoefficient P p j Y:ℂ):=by
    intro j Y hY
    have hYy:Y∈Ico (0:ℝ) y₀:=⟨hY.1.le,hY.2.trans hηy⟩
    have hd:0<density Y:=by
      have hh:=WP.Analysis.density_strictMonoOn ⟨le_rfl,y₀_pos⟩ hYy hY.1
      simpa only[density_zero_value] using hh
    have hν:0<density Y/2:=by positivity
    have hνδ:density Y/2<δ:=hbound (by rw[Real.dist_eq,sub_zero,abs_of_pos hY.1];exact hY.2.trans hηr)
    have hinv:densityY (2*(density Y/2))=Y:=by
      rw[show 2*(density Y/2)=density Y by ring]
      have hs:=WP.Analysis.densityY_spec (density Y) hd.le
      exact WP.Analysis.density_strictMonoOn.injOn hs.1 hYy hs.2
    change originExtractedCoefficientFamily P p S Bc L Z j (Y:ℂ)=_
    rw[htrace j Y ⟨hY.1.le,hY.2.le.trans hηη⟩,hrawν (density Y/2) ⟨hν,hνδ⟩ j,hinv]
  obtain ⟨hrest,hcont,hlim⟩:=origin_canonical_extension_of_raw_matching P p AC η hη hηy
    (fun j=>(hfamily j).1.mono (Metric.ball_subset_ball hηη)) hAC0 hraw
  refine ⟨AC,η/2,E,D,half_pos hη,(half_lt_self hη).trans hηy,hE,hD,?_,hAC0,hrest,hcont,hlim⟩
  intro j
  constructor
  · exact (hfamily j).1.mono (Metric.ball_subset_ball ((half_le_self hη.le).trans hηη))
  · intro z hz
    exact (hfamily j).2 z (hz.trans ((half_le_self hη.le).trans hηη))
end WP.HigherOrder.V5
