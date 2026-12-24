import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLimitLocal
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The actual finite Green limit is harmonic at every original nonpole
point. Local holomorphic conjugates of the approximate Green functions
are normalized at the centre and converge by Borel–Carathéodory. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

private theorem norm_le_five_re_bound
    (f : ℂ → ℂ) (c z : ℂ) (R M : ℝ) (hR : 0 < R) (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (ball c R))
    (hRe : ∀ w ∈ ball c R, (f w).re ≤ M) (h0 : ‖f c‖ ≤ M)
    (hz : z ∈ ball c (R / 2)) : ‖f z‖ ≤ 5 * M := by
  let g (w : ℂ) := f (w + c)
  have hShift : MapsTo (fun w : ℂ => w + c) (ball 0 R) (ball c R) := by
    intro w hw
    rw [mem_ball_iff_norm, add_sub_cancel_right]
    exact mem_ball_zero_iff.mp hw
  have hg : DifferentiableOn ℂ g (ball 0 R) := hf.comp (by fun_prop) hShift
  have hG : MapsTo g (ball 0 R) {w | w.re ≤ M} := fun w hw => hRe _ (hShift hw)
  have hzr : ‖z - c‖ < R / 2 := mem_ball_iff_norm.mp hz
  have hball : z - c ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr
    (hzr.trans (half_lt_self hR))
  have hBC := Complex.borelCaratheodory hM hg hG hR hball
  simp only [g, sub_add_cancel, zero_add] at hBC
  let a := ‖z - c‖
  have hDen : 0 < R - a := by linarith only [hR, hzr]
  have ha : a ≤ R - a := by linarith only [hzr]
  have hb : R + a ≤ 3 * (R - a) := by linarith only [hzr]
  have h₁ : 2 * M * a / (R - a) ≤ 2 * M :=
    (div_le_iff₀ hDen).2 (mul_le_mul_of_nonneg_left ha (by positivity))
  have h₂ : ‖f c‖ * (R + a) / (R - a) ≤ 3 * M := by
    apply (div_le_iff₀ hDen).2
    calc
      _ ≤ M * (R + a) := mul_le_mul_of_nonneg_right h0 (by positivity)
      _ ≤ M * (3 * (R - a)) := mul_le_mul_of_nonneg_left hb hM.le
      _ = _ := by ring
  change ‖f z‖ ≤ 2 * M * a / (R - a) + ‖f c‖ * (R + a) / (R - a) at hBC
  linarith only [hBC,h₁,h₂]

private theorem harmonic_conjugates_uniform_limit_on_inner_disk
    (c : ℂ) (R : ℝ) (hR : 0 < R) (f : ℕ → ℂ → ℝ) (L : ℂ → ℝ)
    (hf : ∀ᶠ n in atTop, HarmonicOnNhd (f n) (ball c R))
    (hL : TendstoUniformlyOn f L atTop (ball c R)) :
    let S := ball c (R / 2)
    ∃ (g : ℕ → ℂ → ℂ) (H : ℂ → ℂ),
      (∀ᶠ n in atTop, DifferentiableOn ℂ (g n) S ∧ EqOn (fun z => (g n z).re) (f n) S) ∧
      DifferentiableOn ℂ H S ∧ EqOn (fun z => (H z).re) L S ∧
      TendstoUniformlyOn g H atTop S := by
  dsimp only
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  have hChoose (n : ℕ) : ∃ g : ℂ → ℂ, N ≤ n →
      DifferentiableOn ℂ g (ball c R) ∧ EqOn (fun z => (g z).re) (f n) (ball c R) ∧ (g c).im = 0 := by
    by_cases hn : N ≤ n
    · obtain ⟨G, hG, hE⟩ := (hN n hn).exists_analyticOnNhd_ball_re_eq
      let g (z : ℂ) := G z - (G c).im * Complex.I
      refine ⟨g, fun _ => ⟨hG.differentiableOn.sub (differentiableOn_const _), ?_, ?_⟩⟩
      · intro z hz
        simpa [g] using hE hz
      · simp [g]
    · exact ⟨fun _ => 0, fun h => (hn h).elim⟩
  choose g hg using hChoose
  let S := ball c (R / 2)
  have hS : S ⊆ ball c R := ball_subset_ball (half_lt_self hR).le
  have hC : UniformCauchySeqOn g atTop S := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    let δ := ε / 20
    have hδ : 0 < δ := by positivity
    obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hL δ hδ)
    refine ⟨max N N₀, fun m hm n hn z hz => ?_⟩
    have hm' : N ≤ m := (le_max_left _ _).trans hm
    have hn' : N ≤ n := (le_max_left _ _).trans hn
    have hm₀ : N₀ ≤ m := (le_max_right _ _).trans hm
    have hn₀ : N₀ ≤ n := (le_max_right _ _).trans hn
    have hDiff (w : ℂ) (hw : w ∈ ball c R) : |f m w - f n w| ≤ 2 * δ := by
      have hTm := hN₀ m hm₀ w hw
      have hTn := hN₀ n hn₀ w hw
      rw [Real.dist_eq, abs_sub_comm (L w)] at hTm
      rw [Real.dist_eq] at hTn
      linarith only [abs_sub_le (f m w) (L w) (f n w), hTm, hTn]
    let G (w : ℂ) := g m w - g n w
    have hG : DifferentiableOn ℂ G (ball c R) := (hg m hm').1.sub (hg n hn').1
    have hGR (w : ℂ) (hw : w ∈ ball c R) : (G w).re ≤ 2 * δ := by
      change (g m w - g n w).re ≤ 2 * δ
      have hm₁ : (g m w).re = f m w := (hg m hm').2.1 hw
      have hn₁ : (g n w).re = f n w := (hg n hn').2.1 hw
      rw [Complex.sub_re, hm₁, hn₁]
      exact (le_abs_self _).trans (hDiff w hw)
    have hc : c ∈ ball c R := mem_ball_self hR
    have hGc : G c = ((f m c - f n c : ℝ) : ℂ) := by
      apply Complex.ext
      · change (g m c - g n c).re = _
        have hm₁ : (g m c).re = f m c := (hg m hm').2.1 hc
        have hn₁ : (g n c).re = f n c := (hg n hn').2.1 hc
        rw [Complex.sub_re, hm₁, hn₁, Complex.ofReal_re]
      · change (g m c - g n c).im = _
        rw [Complex.sub_im, (hg m hm').2.2, (hg n hn').2.2, sub_self, Complex.ofReal_im]
    have hCenter : ‖G c‖ ≤ 2 * δ := by
      rw [hGc, Complex.norm_real, Real.norm_eq_abs]
      exact hDiff c hc
    have hBC := norm_le_five_re_bound G c z R (2 * δ) hR (by positivity) hG hGR hCenter hz
    rw [dist_eq_norm]
    exact hBC.trans_lt (by dsimp [δ]; linarith)
  let H (z : ℂ) := limUnder atTop (fun n => g n z)
  have hP (z : ℂ) (hz : z ∈ S) : Tendsto (fun n => g n z) atTop (𝓝 (H z)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hC.cauchySeq hz))
  have hT : TendstoUniformlyOn g H atTop S := hC.tendstoUniformlyOn_of_tendsto hP
  have hDiff : DifferentiableOn ℂ H S := hT.tendstoLocallyUniformlyOn.differentiableOn
    ((eventually_ge_atTop N).mono fun n hn => ((hg n hn).1).mono hS) isOpen_ball
  have hEq : EqOn (fun z => (H z).re) L S := by
    intro z hz
    have hRe := (Complex.continuous_re.tendsto (H z)).comp (hP z hz)
    have he : (fun n => (g n z).re) =ᶠ[atTop] fun n => f n z :=
      (eventually_ge_atTop N).mono fun n hn => (hg n hn).2.1 (hS hz)
    have hReal : Tendsto (fun n => (g n z).re) atTop (𝓝 (L z)) :=
      (hL.tendsto_at (hS hz)).congr' he.symm
    exact tendsto_nhds_unique hRe hReal
  exact ⟨g,H,(eventually_ge_atTop N).mono fun n hn =>
    ⟨((hg n hn).1).mono hS, ((hg n hn).2.1).mono hS⟩,hDiff,hEq,hT⟩

/-- A locally uniform limit of real harmonic disk functions is harmonic
at the centre. The normalized harmonic conjugates converge together. -/
theorem harmonic_at_of_uniform_limit_on_disk
    (c : ℂ) (R : ℝ) (hR : 0 < R) (f : ℕ → ℂ → ℝ) (L : ℂ → ℝ)
    (hf : ∀ᶠ n in atTop, HarmonicOnNhd (f n) (ball c R))
    (hL : TendstoUniformlyOn f L atTop (ball c R)) : HarmonicAt L c := by
  obtain ⟨_,H,_,hDiff,hEq,_⟩ := harmonic_conjugates_uniform_limit_on_inner_disk c R hR f L hf hL
  have hC : c ∈ ball c (R/2) := mem_ball_self (half_pos hR)
  have hAna := hDiff.analyticAt (isOpen_ball.mem_nhds hC)
  have hNear : (fun z => (H z).re) =ᶠ[𝓝 c] L := by
    filter_upwards [isOpen_ball.mem_nhds hC] with z hz
    exact hEq hz
  exact (harmonicAt_congr_nhds hNear).mp hAna.harmonicAt_re

private theorem real_part_derivative_coordinates
    (g : ℂ → ℂ) (f : ℂ → ℝ) (z : ℂ)
    (hg : DifferentiableAt ℂ g z)
    (hfg : f =ᶠ[𝓝 z] fun w => (g w).re) :
    (fderiv ℝ f z 1, fderiv ℝ f z Complex.I) = ((deriv g z).re, -(deriv g z).im) := by
  have hD := Complex.reCLM.hasFDerivAt.comp z (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [(hD.congr_of_eventuallyEq hfg).fderiv]
  apply Prod.ext
  · simp
  · simp [Complex.mul_re, Complex.I_re, Complex.I_im]

/-- Both original real first derivatives also converge locally uniformly
on the inner disk. They are the two real coordinates of the holomorphic
derivative of the normalized conjugate. -/
theorem harmonic_derivative_coordinates_locally_uniform_on_inner_disk
    (c : ℂ) (R : ℝ) (hR : 0 < R) (f : ℕ → ℂ → ℝ) (L : ℂ → ℝ)
    (hf : ∀ᶠ n in atTop, HarmonicOnNhd (f n) (ball c R))
    (hL : TendstoUniformlyOn f L atTop (ball c R)) :
    TendstoLocallyUniformlyOn
      (fun n z => (fderiv ℝ (f n) z 1, fderiv ℝ (f n) z Complex.I))
      (fun z => (fderiv ℝ L z 1, fderiv ℝ L z Complex.I))
      atTop (ball c (R / 2)) := by
  let S := ball c (R / 2)
  have hS : IsOpen S := isOpen_ball
  obtain ⟨g,H,hg,hDiff,hEq,hT⟩ := harmonic_conjugates_uniform_limit_on_inner_disk c R hR f L hf hL
  have hDer := hT.tendstoLocallyUniformlyOn.deriv (hg.mono fun _ h => h.1) hS
  let A : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod (-Complex.imCLM)
  have hA := A.uniformContinuous.comp_tendstoLocallyUniformlyOn hDer
  have hLeft : ∀ᶠ n in atTop, ∀ z ∈ S,
      Inseparable (A (deriv (g n) z)) (fderiv ℝ (f n) z 1, fderiv ℝ (f n) z Complex.I) := by
    filter_upwards [hg] with n hn z hz
    apply Inseparable.of_eq
    have hd := (hn.1 z hz).differentiableAt (hS.mem_nhds hz)
    have he : f n =ᶠ[𝓝 z] fun w => (g n w).re := by
      filter_upwards [hS.mem_nhds hz] with w hw
      exact (hn.2 hw).symm
    exact (real_part_derivative_coordinates (g n) (f n) z hd he).symm
  apply (hA.congr_inseparable hLeft).congr_right
  intro z hz
  have hd := (hDiff z hz).differentiableAt (hS.mem_nhds hz)
  have he : L =ᶠ[𝓝 z] fun w => (H w).re := by
    filter_upwards [hS.mem_nhds hz] with w hw
    exact (hEq hw).symm
  exact (real_part_derivative_coordinates H L z hd he).symm

private theorem actual_green_exhaustion_holomorphic_chart
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : OrbitSurface Γ)
    (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hUMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hLimit : ∀ q ≠ o, Tendsto (fun n => u n q) atTop (𝓝 (⨆ n, u n q)))
    (z : ℍ) (hz : OrbitSurface.projection Γ z ≠ o) :
    ∃ r > (0 : ℝ),
      closedBall (z : ℂ) r ⊆ UpperHalfPlane.coe ''
        (OrbitSurface.projection Γ ⁻¹' ({o} : Set (OrbitSurface Γ))ᶜ) ∧
      (∀ᶠ n in atTop, HarmonicOnNhd (realComplexLift Γ (u n)) (ball (z : ℂ) r)) ∧
      TendstoUniformlyOn (fun n => realComplexLift Γ (u n))
        (realComplexLift Γ (fun q => ⨆ n, u n q)) atTop (ball (z : ℂ) r) := by
  obtain ⟨r,hr,hSub,hLim⟩ := actual_green_exhaustion_locally_uniform Γ o U hU hUMono hCover u hMono
    hHarmonic hLimit z hz
  let W (n : ℕ) := UpperHalfPlane.coe '' (OrbitSurface.projection Γ ⁻¹' (U n \ {o}))
  have hW (n : ℕ) : IsOpen (W n) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
    (((hU n).sdiff isClosed_singleton).preimage (OrbitSurface.continuous_projection Γ))
  have hM : Monotone W := fun _ _ h =>
    image_mono (preimage_mono fun _ hX => ⟨hUMono h hX.1,hX.2⟩)
  have hD : closedBall (z : ℂ) r ⊆ ⋃ n, W n := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := hSub hw
    have hAll : OrbitSurface.projection Γ v ∈ ⋃ n, U n := hCover ▸ mem_univ _
    obtain ⟨n, hn⟩ := mem_iUnion.mp hAll
    exact mem_iUnion.mpr ⟨n,v,⟨hn,hv⟩,rfl⟩
  obtain ⟨N,hN⟩ := (isCompact_closedBall (z : ℂ) r).elim_directed_cover W hW hD hM.directed_le
  refine ⟨r,hr,hSub,?_,hLim.mono ball_subset_closedBall⟩
  filter_upwards [eventually_ge_atTop N] with n hn w hw
  obtain ⟨v,hv,rfl⟩ := hM hn (hN (ball_subset_closedBall hw))
  exact hHarmonic n v hv

/-- The actual finite Green exhaustion limit is harmonic off the original
pole, in the same native quotient charts as the finite kernels. -/
theorem actual_green_exhaustion_limit_harmonic
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : OrbitSurface Γ)
    (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hUMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hLimit : ∀ q ≠ o, Tendsto (fun n => u n q) atTop (𝓝 (⨆ n, u n q)))
    (z : ℍ) (hz : OrbitSurface.projection Γ z ≠ o) :
    HarmonicAt (realComplexLift Γ (fun q => ⨆ n, u n q)) (z : ℂ) := by
  obtain ⟨r,hr,_,hHar,hLim⟩ := actual_green_exhaustion_holomorphic_chart Γ o U hU hUMono hCover
    u hMono hHarmonic hLimit z hz
  exact harmonic_at_of_uniform_limit_on_disk (z : ℂ) r hr _ _ hHar hLim

/-- First derivatives of the genuine finite Green kernels converge uniformly
on a common original coordinate disk around each nonpole point. -/
theorem actual_green_exhaustion_gradient_locally_uniform
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : OrbitSurface Γ)
    (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hUMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hLimit : ∀ q ≠ o, Tendsto (fun n => u n q) atTop (𝓝 (⨆ n, u n q)))
    (z : ℍ) (hz : OrbitSurface.projection Γ z ≠ o) :
    ∃ r > (0 : ℝ),
      closedBall (z : ℂ) r ⊆ UpperHalfPlane.coe ''
        (OrbitSurface.projection Γ ⁻¹' ({o} : Set (OrbitSurface Γ))ᶜ) ∧
      TendstoUniformlyOn (fun n w => (fderiv ℝ (realComplexLift Γ (u n)) w 1,
        fderiv ℝ (realComplexLift Γ (u n)) w Complex.I))
        (fun w => (fderiv ℝ (realComplexLift Γ (fun q => ⨆ n, u n q)) w 1,
          fderiv ℝ (realComplexLift Γ (fun q => ⨆ n, u n q)) w Complex.I))
        atTop (closedBall (z : ℂ) r) := by
  obtain ⟨r,hr,hSub,hHar,hLim⟩ := actual_green_exhaustion_holomorphic_chart Γ o U hU hUMono hCover
    u hMono hHarmonic hLimit z hz
  refine ⟨r/4,by positivity,(closedBall_subset_closedBall (by linarith only [hr])).trans hSub,?_⟩
  have hDer := harmonic_derivative_coordinates_locally_uniform_on_inner_disk (z : ℂ) r hr _ _ hHar hLim
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hDer
    (closedBall (z : ℂ) (r / 4))
    (closedBall_subset_ball (by linarith only [hr])) (isCompact_closedBall _ _)

end WP.V5.Local.ConformalWitness.AnchoredHull
