import Papers.WP.Proof.HigherOrder.V5JointMorseDomain
import Papers.WP.Proof.HigherOrder.V5ComplexFamilyBounds
import Papers.WP.Proof.Volumes.CompactRawCoefficientLocal
import Papers.WP.Proof.Volumes.InteriorExtractedCoefficientExtension

/-! Original interior extraction coefficients have one jointly holomorphic
G1 family from the same marked family, original Morse matching and true
inverse-Poisson convolution. The entire original X pulls it back to Y. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.Analysis.V5
lemma exists_joint_compact_morse_model_domain_gevrey_one (P : PsiTheory) (p : ℕ)
    (S l Bc : ℂ → ℂ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) xCritical)
    (hS : AnalyticAt ℂ S (x : ℂ)) (hl : AnalyticAt ℂ l (x : ℂ))
    (hBc : AnalyticAt ℂ Bc (x : ℂ)) (hBcr : Bc (x : ℂ) = (extractionB p x : ℂ))
    (hnorm : ∀ᶠ q : ℂ in 𝓝 (x : ℂ), (l q)^2 * ((complexEuler^[2]) S) q = 1)
    (Ω : Set ℂ) (f : ℕ → ℂ → ℂ) (C B : ℝ) (hΩ : IsOpen Ω)
    (hcover : ∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω)
    (hC : 0 < C) (hB : 0 < B) (hf : ∀ j, AnalyticOnNhd ℂ (f j) Ω)
    (hbound : ∀ j z, z ∈ Ω → ‖f j z‖ ≤ C * B^j * (j.factorial : ℝ)) :
    ∃ d : NormalizedMorseModelDomain (compactMorsePhase S l x)
      (compactMorseBase Bc l x) (compactMorseParameter P l x) f B,
      (∀ j, AnalyticOnNhd ℂ (morseTransformedAmplitude
        (compactMorseBase Bc l x) (compactMorseParameter P l x) f d.U j)
        (Metric.ball (0 : ℂ) d.rho ×ˢ Metric.ball (0 : ℂ) d.R)) ∧
      ∀ δ : ℂ, ‖δ‖ < d.rho → ∀ j u, u ∈ Metric.closedBall (0:ℂ) d.R →
        ‖morseTransformedAmplitude (compactMorseBase Bc l x) (compactMorseParameter P l x)
          f d.U j (δ,u)‖ ≤ d.D*B^j*(j.factorial:ℝ) := by
  let T : ℂ × ℂ → ℂ × ℂ := fun z => ((x : ℂ) + z.1, z.2)
  have hT : AnalyticAt ℂ T (0, 0) :=
    (analyticAt_const.add analyticAt_fst).prod analyticAt_snd
  have hT0 : T (0, 0) = ((x : ℂ), 0) := by simp [T]
  have harg : AnalyticAt ℂ (fun z : ℂ × ℂ => compactModelPoint l (T z)) (0, 0) :=
    (compactModelPoint_analyticAt l (x : ℂ) hl).comp_of_eq hT hT0
  have harg0 : compactModelPoint l (T (0, 0)) = (x : ℂ) := by
    rw [hT0, compactModelPoint_axis]
  have hn : Bc (x : ℂ) ≠ 0 := by
    rw [hBcr]
    exact_mod_cast (extractionB_pos_interior p x ⟨hx.1.le, hx.2⟩).ne'
  have hbase : AnalyticAt ℂ (compactMorseBase Bc l x) (0, 0) :=
    (hBc.comp_of_eq harg harg0).div
      (hBc.comp_of_eq (analyticAt_const.add analyticAt_fst) (by simp)) (by simpa using hn)
  have hxN : ‖(x : ℂ)‖ < xCritical := by
    rw [Complex.norm_of_nonneg hx.1.le]
    exact hx.2
  have hpar : AnalyticAt ℂ (compactMorseParameter P l x) (0, 0) :=
    (PositiveConvolution.planarInverse_analyticAt P (x : ℂ) hxN).comp_of_eq harg harg0
  have hpar0 : compactMorseParameter P l x (0, 0) ∈ Ω := by
    change PositiveConvolution.planarInverse P (compactModelPoint l (T (0, 0))) ∈ Ω
    rw [harg0, PositiveConvolution.planarInverse_ofReal P x ⟨hx.1.le, hx.2⟩]
    have hY := (inverseY_branch x ⟨hx.1.le, hx.2⟩).1
    exact hcover _ ⟨hY.1, hY.2.le⟩
  exact exists_joint_normalized_morse_model_domain_gevrey_one (compactMorsePhase S l x)
    (compactMorseBase Bc l x) (compactMorseParameter P l x)
    (centeredExponentialPhase_shifted_analyticAt S l x hS hl) hbase hpar
    (centeredExponentialPhase_shifted_normalized_jets S l x hS hnorm)
    Ω f C B hΩ hpar0 hC hB hf hbound


lemma compact_raw_coefficient_local_gevrey_one_extension (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (α β : ℝ) (hα : 0 < α) (_hαβ : α ≤ β) (hβc : β < xCritical)
    (S l Bc : ℂ → ℂ) (Ω : Set ℂ) (f : ℕ → ℂ → ℂ) (C B : ℝ)
    (hΩ : IsOpen Ω) (hcover : ∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω)
    (hC : 0 < C) (hB : 0 < B) (hf : ∀ j, AnalyticOnNhd ℂ (f j) Ω)
    (hfr : ∀ j Y, Y ∈ Icc (0 : ℝ) y₀ → f j (Y : ℂ) = (HigherOrder.markedCoefficient P p j Y : ℂ))
    (hbound : ∀ j z, z ∈ Ω → ‖f j z‖ ≤ C * B^j * (j.factorial : ℝ))
    (hdata : ∀ x ∈ Icc α β, AnalyticAt ℂ S (x : ℂ) ∧ AnalyticAt ℂ l (x : ℂ) ∧
      ((fun t : ℝ => S (t : ℂ)) =ᶠ[𝓝 x] (fun t : ℝ => (extractionS t : ℂ))) ∧
      l (x : ℂ) = ((Real.sqrt (WP.euler WP.Psi x))⁻¹ : ℝ) ∧
      ∀ᶠ q : ℂ in 𝓝 (x : ℂ), (l q)^2 * ((complexEuler^[2]) S) q = 1)
    (hν : ∀ x ∈ Icc α β, complexEuler S (x : ℂ) = (WP.Psi x : ℂ))
    (hBc : ∀ x ∈ Ico (0 : ℝ) xCritical, AnalyticAt ℂ Bc (x : ℂ) ∧ Bc (x : ℂ) = (extractionB p x : ℂ))
    (x0 : ℝ) (hx0 : x0 ∈ Icc α β) :
    ∃ (F : ℕ → ℂ → ℂ) (R Cr Br : ℝ), 0 < R ∧ 0 < Cr ∧ 0 < Br ∧
      (∀ j, AnalyticOnNhd ℂ (F j) (Metric.ball 0 R)) ∧
      (∀ j z, ‖z‖ < R → ‖F j z‖ ≤ Cr * Br^j * (j.factorial : ℝ)) ∧
      ∀ x ∈ Icc α β, |x-x0| < R → ∀ j,
        F j ((x-x0 : ℝ) : ℂ) = (HigherOrder.rawExtractedCoefficient P p j (inverseY x) : ℂ) := by
  have hphysical (x : ℝ) (hx : x ∈ Icc α β) : x ∈ Ioo (0 : ℝ) xCritical :=
    ⟨hα.trans_le hx.1,hx.2.trans_lt hβc⟩
  obtain ⟨d,hjoint,hstrong⟩ := exists_joint_compact_morse_model_domain_gevrey_one P p S l Bc x0 (hphysical x0 hx0)
    (hdata x0 hx0).1 (hdata x0 hx0).2.1
    (hBc x0 ⟨(hphysical x0 hx0).1.le,(hphysical x0 hx0).2⟩).1
    (hBc x0 ⟨(hphysical x0 hx0).1.le,(hphysical x0 hx0).2⟩).2
    (hdata x0 hx0).2.2.2.2 Ω f C B hΩ hcover hC hB hf hbound
  let H : ℕ → ℂ × ℂ → ℂ := fun s => morseTransformedAmplitude
    (compactMorseBase Bc l x0) (compactMorseParameter P l x0) f d.U s
  let G : ℕ → ℂ → ℂ := fun j δ => gaussianModelCoefficient (fun s u => H s (δ,u)) j
  let Bg : ℝ := 2 * max B (2/d.R^2)
  have hBg : 0 < Bg := mul_pos (by norm_num) (hB.trans_le (le_max_left _ _))
  have hGa (j : ℕ) : AnalyticOnNhd ℂ (G j) (Metric.ball 0 d.rho) := by
    intro δ hδ
    exact gaussian_model_coefficient_parameter_analyticAt H δ j
      (fun s => hjoint s (δ,0) ⟨hδ,Metric.mem_ball_self d.R_pos⟩)
  have hGb (j : ℕ) (δ : ℂ) (hδ : ‖δ‖ < d.rho) :
      ‖G j δ‖ ≤ d.D * Bg^j * (j.factorial : ℝ) :=
    gaussian_model_coefficients_gevrey_one (fun s u => H s (δ,u)) d.D B d.R d.D_pos.le hB.le d.R_pos
      (d.post_diff δ hδ) (fun s u hu => hstrong δ hδ s u (Metric.sphere_subset_closedBall hu)) j
  have hY0 := (inverseY_branch x0 ⟨(hphysical x0 hx0).1.le,(hphysical x0 hx0).2⟩).1
  have hY0p : 0 < inverseY x0 := by
    by_contra hn
    have he : inverseY x0 = 0 := le_antisymm (le_of_not_gt hn) hY0.1
    have he' := (inverseY_branch x0 ⟨(hphysical x0 hx0).1.le,(hphysical x0 hx0).2⟩).2
    rw [he,XR_zero] at he'
    linarith [(hphysical x0 hx0).1]
  have hP0 : 0 < WP.Psi x0 := by
    have he := density_strictMonoOn ⟨le_rfl,y₀_pos⟩ hY0 hY0p
    rw [density_zero_value] at he
    exact half_pos he
  let T : ℂ → ℂ := fun δ => (complexEuler S ((x0 : ℂ)+δ))⁻¹
  have hT : AnalyticAt ℂ T 0 := by
    apply ((complexEuler_analyticAt S (x0 : ℂ) (hdata x0 hx0).1).comp_of_eq
      (analyticAt_const.add analyticAt_id) (by simp)).inv
    change complexEuler S ((x0 : ℂ)+0) ≠ 0
    rw [add_zero,hν x0 hx0]
    exact_mod_cast hP0.ne'
  let M : ℝ := ‖T 0‖+1
  have hM : 0 < M := by dsimp [M]; positivity
  have hMb : ∀ᶠ δ : ℂ in 𝓝 0, ‖T δ‖ ≤ M :=
    (hT.continuousAt.norm.tendsto.eventually (eventually_lt_nhds (by dsimp [M]; linarith))).mono (fun δ hδ => hδ.le)
  have hgood : ∀ᶠ δ : ℂ in 𝓝 0, AnalyticAt ℂ T δ ∧ ‖T δ‖ ≤ M :=
    hT.eventually_analyticAt.and hMb
  obtain ⟨Rt,hRt,hTa⟩ := Metric.eventually_nhds_iff.mp hgood
  let R : ℝ := min d.rho Rt / 2
  have hR : 0 < R := half_pos (lt_min d.rho_pos hRt)
  have hRρ : R < d.rho := (half_lt_self (lt_min d.rho_pos hRt)).trans_le (min_le_left _ _)
  have hRRt : R < Rt := (half_lt_self (lt_min d.rho_pos hRt)).trans_le (min_le_right _ _)
  obtain ⟨Cp,Bp,hCp,hBp,hcb⟩ := GevreyOneAsymptotic.coeff_bound
    (fun x => (poissonNormalizer x)⁻¹) (HigherOrder.poissonStirlingSeries⁻¹) poissonNormalizer_inv_gevrey_one
  let c : ℕ → ℝ := fun j => PowerSeries.coeff j (HigherOrder.poissonStirlingSeries⁻¹)
  let F : ℕ → ℂ → ℂ := scaledSeriesConvolution G c T
  let Br : ℝ := 2 * max Bg (Bp*M)
  have hBr : 0 < Br := mul_pos (by norm_num) (hBg.trans_le (le_max_left _ _))
  have hGaR (j : ℕ) : AnalyticOnNhd ℂ (G j) (Metric.ball 0 R) :=
    (hGa j).mono (Metric.ball_subset_ball hRρ.le)
  have hTaR : AnalyticOnNhd ℂ T (Metric.ball 0 R) := by
    intro z hz
    exact (hTa (show dist z 0 < Rt from
      (show dist z 0 < R from hz).trans hRRt)).1
  refine ⟨F,R,d.D*Cp,Br,hR,mul_pos d.D_pos hCp,hBr,
    (fun j => scaledSeriesConvolution_analyticOnNhd G c T _ hGaR hTaR j),?_,?_⟩
  · intro j z hz
    exact scaledSeriesConvolution_gevrey_one_bound G c T d.D Bg Cp Bp M d.D_pos.le hBg.le
      hCp.le hBp.le hM.le z (fun i => hGb i z (hz.trans hRρ)) hcb
      (hTa (by rw [dist_zero_right]; exact hz.trans hRRt)).2 j
  · intro x hx hxr j
    let δ : ℂ := ((x-x0 : ℝ) : ℂ)
    have hδR : ‖δ‖ < R := by rw [Complex.norm_real,Real.norm_eq_abs]; exact hxr
    have hδ : ‖δ‖ < d.rho := hδR.trans hRρ
    have hadd : (x0 : ℂ)+δ=(x : ℂ) := by dsimp [δ]; push_cast; ring
    have hnum := compact_raw_numerator_coefficients_of_domain P p hp S l Bc (x0 : ℂ) Ω f B
      hΩ hcover hf hfr hBc d δ hδ x (hphysical x hx) hadd
      (hdata x hx).1 (hdata x hx).2.2.1 (hdata x hx).2.2.2.1 (hdata x hx).2.2.2.2.self_of_nhds
    have hconv := raw_extraction_complex_morse_convolution P p hp x (hphysical x hx) j
      (fun i => G i δ) (fun i hi => hnum i)
    have hraw : HigherOrder.rawExtractedCoefficient P p j (inverseY x) =
        PowerSeries.coeff (2*j) (HigherOrder.extractionNumerator P p x*(HigherOrder.extractionDenominator x)⁻¹) := by
      unfold HigherOrder.rawExtractedCoefficient
      rw [(inverseY_branch x ⟨(hphysical x hx).1.le,(hphysical x hx).2⟩).2]
    have hTx : T δ = (WP.Psi x : ℂ)⁻¹ := by dsimp only [T]; rw [hadd,hν x hx]
    rw [hraw,hconv]
    dsimp only [F,scaledSeriesConvolution,c]
    rw [hTx]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [δ]
    push_cast
    simp only [inv_pow,div_eq_mul_inv]

lemma interior_extractedCoefficient_local_gevrey_one_extension (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (Ω : Set ℂ) (f : ℕ → ℂ → ℂ) (C0 B0 : ℝ)
    (hΩ : IsOpen Ω) (hcover : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ω)
    (hC0 : 0 < C0) (hB0 : 0 < B0) (hfa : ∀ j, AnalyticOnNhd ℂ (f j) Ω)
    (hfr : ∀ j Y, Y ∈ Icc (0:ℝ) y₀ → f j (Y:ℂ) = (HigherOrder.markedCoefficient P p j Y:ℂ))
    (hfb : ∀ j z, z ∈ Ω → ‖f j z‖ ≤ C0*B0^j*(j.factorial:ℝ))
    (Y0 : ℝ) (hY0 : Y0 ∈ Ioo (0 : ℝ) y₀) :
    ∃ r C B : ℝ, 0 < r ∧ 0 < C ∧ 0 < B ∧ ∃ F : ℕ → ℂ → ℂ,
      (∀ j, AnalyticOnNhd ℂ (F j) (Metric.ball (Y0 : ℂ) r)) ∧
      (∀ j Y, Y ∈ Icc (0 : ℝ) y₀ → (Y : ℂ) ∈ Metric.ball (Y0 : ℂ) r →
        F j (Y : ℂ) = (HigherOrder.extractedCoefficient P p j Y : ℂ)) ∧
      ∀ j z, z ∈ Metric.ball (Y0 : ℂ) r → ‖F j z‖ ≤ C * B^j * (j.factorial : ℝ) := by
  let x0 : ℝ := XR Y0
  have hx0 : x0 ∈ Ioo (0 : ℝ) xCritical := by
    constructor
    · simpa only [XR_zero] using XR_strictMonoOn (show (0 : ℝ) ∈ Iic y₀ from y₀_pos.le)
        (show Y0 ∈ Iic y₀ from hY0.2.le) hY0.1
    · exact XR_strictMonoOn (show Y0 ∈ Iic y₀ from hY0.2.le) (show y₀ ∈ Iic y₀ from by simp) hY0.2
  let α : ℝ := x0/2
  let β : ℝ := (x0+xCritical)/2
  have hα : 0 < α := half_pos hx0.1
  have hβc : β < xCritical := by dsimp [β]; linarith [hx0.2]
  have hx0I : x0 ∈ Ioo α β := by dsimp [α,β]; constructor <;> linarith [hx0.1,hx0.2]
  have hαβ : α ≤ β := hx0I.1.le.trans hx0I.2.le
  obtain ⟨S,l,hData⟩ := actual_compact_exponential_phase_data α β hα hαβ hβc
  obtain ⟨Bc,hBc0,hBc⟩ := extractionB_complex_extension P p
  obtain ⟨G,R,C,B,hR,hC,hB,hGa,hGb,hGr⟩ := compact_raw_coefficient_local_gevrey_one_extension P p hp
    α β hα hαβ hβc S l Bc Ω f C0 B0 hΩ hcover hC0 hB0 hfa hfr hfb
    (fun x hx => by
      have hd := hData x hx
      exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.2.2.1,hd.2.2.2.2.2.2⟩)
    (fun x hx => (hData x hx).2.2.2.1) hBc x0 ⟨hx0I.1.le,hx0I.2.le⟩
  let q : ℂ → ℂ := fun z => X z - (x0 : ℂ)
  have hq : AnalyticAt ℂ q (Y0 : ℂ) := (X_differentiable.analyticAt _).sub analyticAt_const
  have hq0 : q (Y0 : ℂ) = 0 := by dsimp only [q,x0]; rw [X_ofReal_XR,sub_self]
  have hqsmall : ∀ᶠ z : ℂ in 𝓝 (Y0 : ℂ), ‖q z‖ < R :=
    hq.continuousAt.norm.tendsto.eventually (eventually_lt_nhds (by rw [hq0,norm_zero]; exact hR))
  have hXRcont : ContinuousAt XR Y0 := by
    have ht : ContinuousAt (fun Y : ℝ => X (Y : ℂ)) Y0 :=
      ContinuousAt.comp (f := fun Y : ℝ => (Y : ℂ)) (x := Y0)
        (X_differentiable (Y0 : ℂ)).continuousAt Complex.continuous_ofReal.continuousAt
    exact Complex.continuous_re.continuousAt.comp ht
  have hXRnear : ∀ᶠ Y : ℝ in 𝓝 Y0, XR Y ∈ Ioo α β :=
    hXRcont.tendsto.eventually (isOpen_Ioo.mem_nhds hx0I)
  have hqreal : ∀ᶠ Y : ℝ in 𝓝 Y0, ‖q (Y : ℂ)‖ < R :=
    (Complex.continuous_ofReal.tendsto Y0).eventually hqsmall
  have htrace : ∀ᶠ Y : ℝ in 𝓝 Y0, Y ∈ Icc (0 : ℝ) y₀ →
      ∀ j, G j (q (Y : ℂ)) = (HigherOrder.extractedCoefficient P p j Y : ℂ) := by
    filter_upwards [hXRnear,hqreal] with Y hx hqr hY j
    have hqY : q (Y : ℂ) = ((XR Y-x0 : ℝ) : ℂ) := by
      dsimp only [q]
      rw [X_ofReal_XR,Complex.ofReal_sub]
    have hdist : |XR Y-x0| < R := by
      rw [hqY,Complex.norm_real,Real.norm_eq_abs] at hqr
      exact hqr
    have he := hGr (XR Y) ⟨hx.1.le,hx.2.le⟩ hdist j
    have hInv : inverseY (XR Y) = Y := inverseY_eq_of_root (XR Y) Y hY.2 rfl
    rw [hInv] at he
    have hYzero : Y ≠ 0 := by
      intro hz
      have hxp : 0 < XR Y := hα.trans hx.1
      rw [hz,XR_zero] at hxp
      linarith
    have hYcrit : Y ≠ y₀ := by
      intro hz
      have hxc : XR Y < xCritical := hx.2.trans hβc
      rw [hz] at hxc
      exact (lt_irrefl (XR y₀)) hxc
    rw [hqY]
    simpa only [HigherOrder.extractedCoefficient,ite_eq_right hYzero,ite_eq_right hYcrit] using he
  obtain ⟨r,hr,hFa,hFr,hFb⟩ := bounded_complex_family_gevrey_one_local_pullback 0 y₀ Y0
    (fun j Y => (HigherOrder.extractedCoefficient P p j Y : ℂ)) G q R C B hR hGa hGb hq hq0 htrace
  exact ⟨r,C,B,hr,hC,hB,(fun j z => G j (q z)),hFa,hFr,hFb⟩
end WP.Analysis.V5
