import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLimitHarmonic
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenUnitSource

/-! The first derivatives converge locally on the genuine quotient.
The original normalized weak source then passes to the finite Green
limit against each of the same compact tests constant near the pole. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ContDiff ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

private theorem continuousAt_fderiv_component {u : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 1 u z) (v : ℂ) :
    ContinuousAt (fun w => fderiv ℝ u w v) z :=
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp
    (hu.continuousAt_fderiv (by norm_num))

private theorem real_part_lift_fderiv_zero_of_eventually_const
    (Γ : Subgroup SL(2, ℝ)) (v : OrbitSurface Γ → ℝ) (z : ℍ) (a : ℝ)
    (h : v =ᶠ[𝓝 (OrbitSurface.projection Γ z)] fun _ => a) :
    fderiv ℝ (realComplexLift Γ v) (z : ℂ) = 0 := by
  have he : realComplexLift Γ v =ᶠ[𝓝 (z : ℂ)] fun _ => a := by
    change ∀ᶠ w : ℂ in 𝓝 (z : ℂ), realComplexLift Γ v w = a
    rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z,Filter.eventually_map]
    have hp := (OrbitSurface.continuous_projection Γ).continuousAt.eventually h
    filter_upwards [hp] with w hw
    exact (realComplexLift_projection Γ v w).trans hw
  rw [he.fderiv_eq]
  simp

private theorem quotientGradientPair_continuousOn
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (O : Set (OrbitSurface Γ)) (hO : IsOpen O)
    (u v : OrbitSurface Γ → ℝ)
    (hu : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ O →
      ContDiffAt ℝ 1 (realComplexLift Γ u) (z : ℂ))
    (hv : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ O →
      ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ)) :
    ContinuousOn (quotientGradientPair Γ O u v
      (fun z hz => (hu z hz).differentiableAt (by norm_num))
      (fun z hz => (hv z hz).differentiableAt (by norm_num))) O := by
  intro q hq
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  let F := quotientGradientPair Γ O u v
    (fun z hz => (hu z hz).differentiableAt (by norm_num))
    (fun z hz => (hv z hz).differentiableAt (by norm_num))
  let a (w : ℍ) := w.im ^ 2 * (fderiv ℝ (realComplexLift Γ u) (w : ℂ) 1 *
      fderiv ℝ (realComplexLift Γ v) (w : ℂ) 1 +
      fderiv ℝ (realComplexLift Γ u) (w : ℂ) Complex.I *
      fderiv ℝ (realComplexLift Γ v) (w : ℂ) Complex.I)
  have hE : a =ᶠ[𝓝 z] F ∘ OrbitSurface.projection Γ := by
    have hN := (OrbitSurface.continuous_projection Γ).continuousAt.preimage_mem_nhds (hO.mem_nhds hq)
    filter_upwards [hN] with w hw
    exact (quotientGradientPair_projection Γ O u v
      (fun z hz => (hu z hz).differentiableAt (by norm_num))
      (fun z hz => (hv z hz).differentiableAt (by norm_num)) w hw).symm
  have hD (e : ℂ) : ContinuousAt (fun w : ℍ => fderiv ℝ (realComplexLift Γ u) (w : ℂ) e) z :=
    (continuousAt_fderiv_component (hu z hq) e).comp UpperHalfPlane.continuous_coe.continuousAt
  have hT (e : ℂ) : ContinuousAt (fun w : ℍ => fderiv ℝ (realComplexLift Γ v) (w : ℂ) e) z :=
    (continuousAt_fderiv_component (hv z hq) e).comp UpperHalfPlane.continuous_coe.continuousAt
  have hA : ContinuousAt a z := (UpperHalfPlane.continuous_im.continuousAt.pow 2).mul
    (((hD 1).mul (hT 1)).add ((hD Complex.I).mul (hT Complex.I)))
  apply ContinuousAt.continuousWithinAt
  change Tendsto F (𝓝 (OrbitSurface.projection Γ z)) (𝓝 (F (OrbitSurface.projection Γ z)))
  rw [← (OrbitSurface.isOpenQuotientMap_projection Γ).map_nhds_eq z, tendsto_map'_iff]
  exact hA.congr hE

private theorem test_pair_zero_of_eventually_const
    (Γ : Subgroup SL(2, ℝ)) (O : Set (OrbitSurface Γ)) (u v : OrbitSurface Γ → ℝ)
    (hu : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ O → DifferentiableAt ℝ (realComplexLift Γ u) (z : ℂ))
    (hv : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ O → DifferentiableAt ℝ (realComplexLift Γ v) (z : ℂ))
    (q : OrbitSurface Γ) (hq : q ∈ O) (a : ℝ) (h : v =ᶠ[𝓝 q] fun _ => a) :
    quotientGradientPair Γ O u v hu hv q = 0 := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  rw [quotientGradientPair_projection Γ O u v hu hv z hq,
    real_part_lift_fderiv_zero_of_eventually_const Γ v z a h]
  simp

/-- The actual physical gradient pairing against a fixed smooth test
converges locally uniformly on the original punctured quotient. -/
theorem actual_green_exhaustion_pair_locally_uniform
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : OrbitSurface Γ)
    (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hUMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hLimit : ∀ q ≠ o, Tendsto (fun n => u n q) atTop (𝓝 (⨆ n, u n q)))
    (v : OrbitSurface Γ → ℝ) (hv : ∀ z : ℍ, OrbitSurface.projection Γ z ≠ o →
      ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ)) :
    let L (q : OrbitSurface Γ) := ⨆ n, u n q
    let hHL := actual_green_exhaustion_limit_harmonic Γ o U hU hUMono hCover u hMono hHarmonic hLimit
    let F (n : ℕ) := quotientGradientPair Γ (U n \ {o}) (u n) v
      (fun z hz => (hHarmonic n z hz).1.differentiableAt (by norm_num))
      (fun z hz => (hv z hz.2).differentiableAt (by norm_num))
    let G := quotientGradientPair Γ ({o} : Set (OrbitSurface Γ))ᶜ L v
      (fun z hz => (hHL z hz).1.differentiableAt (by norm_num))
      (fun z hz => (hv z hz).differentiableAt (by norm_num))
    TendstoLocallyUniformlyOn F G atTop ({o} : Set (OrbitSurface Γ))ᶜ := by
  dsimp only
  let L (q : OrbitSurface Γ) := ⨆ n, u n q
  let hHL := actual_green_exhaustion_limit_harmonic Γ o U hU hUMono hCover u hMono hHarmonic hLimit
  let F (n : ℕ) := quotientGradientPair Γ (U n \ {o}) (u n) v
    (fun z hz => (hHarmonic n z hz).1.differentiableAt (by norm_num))
    (fun z hz => (hv z hz.2).differentiableAt (by norm_num))
  let G := quotientGradientPair Γ ({o} : Set (OrbitSurface Γ))ᶜ L v
    (fun z hz => (hHL z hz).1.differentiableAt (by norm_num))
    (fun z hz => (hv z hz).differentiableAt (by norm_num))
  change TendstoLocallyUniformlyOn F G atTop ({o} : Set (OrbitSurface Γ))ᶜ
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε q hq
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  obtain ⟨r₀,hr₀,_,hGrad⟩ := actual_green_exhaustion_gradient_locally_uniform Γ o U hU
    hUMono hCover u hMono hHarmonic hLimit z hq
  have hZ : OrbitSurface.projection Γ z ∈ ⋃ n, U n := hCover.symm ▸ mem_univ _
  obtain ⟨N,hN⟩ := mem_iUnion.mp hZ
  let S := UpperHalfPlane.coe '' (OrbitSurface.projection Γ ⁻¹' (U N \ {o}))
  have hSopen : IsOpen S := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
    (((hU N).sdiff isClosed_singleton).preimage (OrbitSurface.continuous_projection Γ))
  have hzS : (z : ℂ) ∈ S := ⟨z,⟨hN,hq⟩,rfl⟩
  obtain ⟨r₁,hr₁,hR⟩ := Metric.mem_nhds_iff.mp (hSopen.mem_nhds hzS)
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  let B := ball (z : ℂ) r
  have hBS : B ⊆ S := (ball_subset_ball (min_le_right _ _)).trans hR
  have hBB : B ⊆ closedBall (z : ℂ) r₀ := (ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall
  let X (w : ℂ) := fderiv ℝ (realComplexLift Γ v) w 1
  let Y (w : ℂ) := fderiv ℝ (realComplexLift Γ v) w Complex.I
  let P (w : ℂ) := w.im ^ 2
  let x (n : ℕ) (w : ℂ) := fderiv ℝ (realComplexLift Γ (u n)) w 1
  let y (n : ℕ) (w : ℂ) := fderiv ℝ (realComplexLift Γ (u n)) w Complex.I
  let xL (w : ℂ) := fderiv ℝ (realComplexLift Γ L) w 1
  let yL (w : ℂ) := fderiv ℝ (realComplexLift Γ L) w Complex.I
  let a (n : ℕ) (w : ℂ) := P w * (x n w * X w + y n w * Y w)
  let b (w : ℂ) := P w * (xL w * X w + yL w * Y w)
  have hV (w : ℂ) (hw : w ∈ B) : ContDiffAt ℝ 1 (realComplexLift Γ v) w := by
    obtain ⟨w',hw',rfl⟩ := hBS hw
    exact hv w' hw'.2
  have hL (w : ℂ) (hw : w ∈ B) : ContDiffAt ℝ 1 (realComplexLift Γ L) w := by
    obtain ⟨w',hw',rfl⟩ := hBS hw
    exact (hHL w' hw'.2).1.of_le (by norm_num)
  have hCX : ContinuousOn X B := fun w hw =>
    (continuousAt_fderiv_component (hV w hw) 1).continuousWithinAt
  have hCY : ContinuousOn Y B := fun w hw =>
    (continuousAt_fderiv_component (hV w hw) Complex.I).continuousWithinAt
  have hCx : ContinuousOn xL B := fun w hw =>
    (continuousAt_fderiv_component (hL w hw) 1).continuousWithinAt
  have hCy : ContinuousOn yL B := fun w hw =>
    (continuousAt_fderiv_component (hL w hw) Complex.I).continuousWithinAt
  have hCP : ContinuousOn P B := (Complex.continuous_im.pow 2).continuousOn
  have hC (a : ℂ → ℝ) : TendstoLocallyUniformlyOn (fun _ : ℕ => a) a atTop B := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro d hd w hw
    refine ⟨univ,univ_mem,Eventually.of_forall fun _ v _ => ?_⟩
    rwa [dist_self]
  have hG' := (hGrad.mono hBB).tendstoLocallyUniformlyOn
  have hx : TendstoLocallyUniformlyOn x xL atTop B :=
    uniformContinuous_fst.comp_tendstoLocallyUniformlyOn hG'
  have hy : TendstoLocallyUniformlyOn y yL atTop B :=
    uniformContinuous_snd.comp_tendstoLocallyUniformlyOn hG'
  have hConv : TendstoLocallyUniformlyOn a b atTop B :=
    (hC P).fun_mul₀
      ((hx.fun_mul₀ (hC X) hCx hCX).fun_add (hy.fun_mul₀ (hC Y) hCy hCY))
      hCP ((hCx.mul hCX).add (hCy.mul hCY))
  let W := closedBall (z : ℂ) (r/2)
  have hWB : W ⊆ B := closedBall_subset_ball (half_lt_self hr)
  have hUniform := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hConv W hWB
    (isCompact_closedBall _ _)
  let V := OrbitSurface.projection Γ '' (UpperHalfPlane.coe ⁻¹' ball (z : ℂ) (r/2))
  have hVopen : IsOpen V := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
    (isOpen_ball.preimage UpperHalfPlane.continuous_coe)
  have hzV : OrbitSurface.projection Γ z ∈ V := ⟨z,mem_ball_self (half_pos hr),rfl⟩
  refine ⟨V,nhdsWithin_le_nhds (hVopen.mem_nhds hzV),?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUniform ε hε,eventually_ge_atTop N]
    with n hn hNN q' hq'
  obtain ⟨w,hw,rfl⟩ := hq'
  have hwW : (w : ℂ) ∈ W := ball_subset_closedBall hw
  obtain ⟨w',hw',he⟩ := hBS (hWB hwW)
  have hwN : OrbitSurface.projection Γ w ∈ U N \ {o} :=
    (UpperHalfPlane.coe_injective he) ▸ hw'
  have hwn : OrbitSurface.projection Γ w ∈ U n \ {o} :=
    ⟨hUMono hNN hwN.1,hwN.2⟩
  have hYf : F n (OrbitSurface.projection Γ w) = a n (w : ℂ) :=
    quotientGradientPair_projection Γ (U n \ {o}) (u n) v _ _ w hwn
  have hYg : G (OrbitSurface.projection Γ w) = b (w : ℂ) :=
    quotientGradientPair_projection Γ ({o} : Set (OrbitSurface Γ))ᶜ L v _ _ w hwN.2
  rw [hYf,hYg]
  exact hn (w : ℂ) hwW

/-- The original finite Green limit retains exactly the same unit weak
source tested against all actual compact tests constant near its pole. -/
theorem actual_green_exhaustion_limit_unit_source
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hUMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hUnit : ∀ n, HasGreenUnitSource Γ (U n) o (u n) (hHarmonic n))
    (hLimit : ∀ q ≠ o, Tendsto (fun n => u n q) atTop (𝓝 (⨆ n, u n q))) :
    let L (q : OrbitSurface Γ) := ⨆ n, u n q
    let hHL := actual_green_exhaustion_limit_harmonic Γ o U hU hUMono hCover u hMono hHarmonic hLimit
    HasGreenUnitSource Γ univ o L (fun z hz => hHL z hz.2) := by
  dsimp only
  intro v hSupport _ hConst hv
  let L (q : OrbitSurface Γ) := ⨆ n, u n q
  let hHL := actual_green_exhaustion_limit_harmonic Γ o U hU hUMono hCover u hMono hHarmonic hLimit
  let μ := OrbitSurface.area Γ
  let O := (univ : Set (OrbitSurface Γ)) \ {o}
  have hO : IsOpen O := isOpen_univ.sdiff isClosed_singleton
  have hOeq : O = ({o} : Set (OrbitSurface Γ))ᶜ := by ext z; simp [O]
  have hvC (z : ℍ) (hz : OrbitSurface.projection Γ z ≠ o) :
      ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ) := hv z ⟨mem_univ _,hz⟩
  let F (n : ℕ) := quotientGradientPair Γ (U n \ {o}) (u n) v
    (fun z hz => (hHarmonic n z hz).1.differentiableAt (by norm_num))
    (fun z hz => (hvC z hz.2).differentiableAt (by norm_num))
  let G := quotientGradientPair Γ O L v
    (fun z hz => (hHL z hz.2).1.differentiableAt (by norm_num))
    (fun z hz => (hvC z hz.2).differentiableAt (by norm_num))
  change (∫ q in O, G q ∂μ) = v o
  obtain ⟨V,hV,hVo,hoV⟩ := _root_.mem_nhds_iff.mp
    (show {q | v q = v o} ∈ 𝓝 o from hConst)
  let K := tsupport v \ V
  have hKC : IsCompact K := hSupport.of_isClosed_subset (isClosed_closure.sdiff hVo) sdiff_subset
  have hKO : K ⊆ O := fun q hq => ⟨mem_univ q,fun he => hq.2 (he.symm ▸ hoV)⟩
  have hO_n (n : ℕ) : U n \ {o} ⊆ O := fun q hq => ⟨mem_univ q,hq.2⟩
  have hConstOff (q : OrbitSurface Γ) (hq : q ∉ K) :
      ∃ a : ℝ, v =ᶠ[𝓝 q] fun _ => a := by
    by_cases hqV : q ∈ V
    · refine ⟨v o,?_⟩
      filter_upwards [hVo.mem_nhds hqV] with p hp
      exact hV hp
    · have hqS : q ∉ tsupport v := fun hh => hq ⟨hh,hqV⟩
      refine ⟨0,?_⟩
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hqS] with p hp
      exact Function.notMem_support.mp (fun h => hp (subset_closure h))
  have hIntG : (∫ q in O, G q ∂μ) = ∫ q in K, G q ∂μ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO.measurableSet hKO
    intro q hq
    obtain ⟨a,ha⟩ := hConstOff q hq.2
    exact test_pair_zero_of_eventually_const Γ O L v _ _ q hq.1 a ha
  have hAll : tsupport v ⊆ ⋃ n, U n := hCover ▸ subset_univ _
  obtain ⟨N,hN⟩ := hSupport.elim_directed_cover U hU hAll hUMono.directed_le
  have hDuring (n : ℕ) (hn : N ≤ n) : K ⊆ U n \ {o} := fun q hq =>
    ⟨hUMono hn (hN hq.1),(hKO hq).2⟩
  have hFn (n : ℕ) (hn : N ≤ n) : (∫ q in K, F n q ∂μ) = v o := by
    have hEq : (∫ q in U n \ {o}, F n q ∂μ) = ∫ q in K, F n q ∂μ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        ((hU n).sdiff isClosed_singleton).measurableSet (hDuring n hn)
      intro q hq
      obtain ⟨a,ha⟩ := hConstOff q hq.2
      exact test_pair_zero_of_eventually_const Γ (U n \ {o}) (u n) v _ _ q hq.1 a ha
    rw [← hEq]
    exact hUnit n v hSupport (hN.trans (hUMono hn)) hConst (fun z hz => hvC z hz.2)
  have hLocal : TendstoLocallyUniformlyOn F G atTop O := by
    rw [hOeq]
    have hLoc := actual_green_exhaustion_pair_locally_uniform Γ o U hU
      hUMono hCover u hMono hHarmonic hLimit v hvC
    apply hLoc.congr_right
    intro q hq
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
    unfold G
    rw [quotientGradientPair_projection Γ ({o} : Set (OrbitSurface Γ))ᶜ L v _ _ z hq,
      quotientGradientPair_projection Γ O L v _ _ z (hOeq.symm ▸ hq)]
  have hUniform := (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).mp hLocal K hKO hKC
  have hContG : ContinuousOn G O := quotientGradientPair_continuousOn Γ O hO L v
    (fun z hz => (hHL z hz.2).1.of_le (by norm_num)) (fun z hz => hvC z hz.2)
  have hGI : IntegrableOn G K μ := (hContG.mono hKO).integrableOn_compact hKC
  have hFI (n : ℕ) (hn : N ≤ n) : IntegrableOn (F n) K μ := by
    have hF : ContinuousOn (F n) (U n \ {o}) :=
      quotientGradientPair_continuousOn Γ (U n \ {o}) ((hU n).sdiff isClosed_singleton) (u n) v
        (fun z hz => (hHarmonic n z hz).1.of_le (by norm_num)) (fun z hz => hvC z hz.2)
    exact (hF.mono (hDuring n hn)).integrableOn_compact hKC
  have hT : Tendsto (fun n => ∫ q in K, F n q ∂μ) atTop (𝓝 (∫ q in K, G q ∂μ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := ε / (μ.real K + 1)
    have hd : 0 < d := div_pos hε (by linarith only [measureReal_nonneg (μ := μ) (s := K)])
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUniform d hd, eventually_ge_atTop N]
      with n hn hn'
    have hNorm (q : OrbitSurface Γ) (hq : q ∈ K) : ‖F n q - G q‖ ≤ d := by
      rw [← dist_eq_norm,dist_comm]
      exact (hn q hq).le
    have hIne := norm_setIntegral_le_of_norm_le_const (μ := μ) hKC.measure_lt_top hNorm
    rw [integral_sub (hFI n hn') hGI] at hIne
    rw [dist_eq_norm]
    apply hIne.trans_lt
    have heq : d * (μ.real K + 1) = ε :=
      div_mul_cancel₀ _ (by linarith only [measureReal_nonneg (μ := μ) (s := K)])
    linarith only [heq,hd]
  have hTarget : Tendsto (fun n => ∫ q in K, F n q ∂μ) atTop (𝓝 (v o)) :=
    tendsto_nhds_of_eventually_eq ((eventually_ge_atTop N).mono hFn)
  exact hIntG.trans (tendsto_nhds_unique hT hTarget)

end WP.V5.Local.ConformalWitness.AnchoredHull
