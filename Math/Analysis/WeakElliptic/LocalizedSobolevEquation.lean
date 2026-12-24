import Math.Analysis.WeakElliptic.SobolevCutoffs
import Math.Analysis.WeakElliptic.SobolevSmoothRepresentative
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Module

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Laplacian LineDeriv SchwartzMap Topology

namespace WP.Analysis.WeakElliptic
open TemperedDistribution

/-- The ambient tempered distribution of a smooth compactly supported source. -/
def compactSourceDistribution (f : ℂ → ℂ) : 𝓢'(ℂ, ℂ) :=
  (volume : Measure ℂ).toTemperedDistribution ∘L
    SchwartzMap.smulLeftCLM ℂ f

private theorem compactSourceDistribution_memSobolev
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (s : ℝ) : MemSobolev s 2 (compactSourceDistribution f) := by
  let F : 𝓢(ℂ, ℂ) := hfc.toSchwartzMap hf
  have hF : (F : 𝓢'(ℂ, ℂ)) = compactSourceDistribution f := by
    ext1 ψ
    rw [SchwartzMap.toTemperedDistributionCLM_apply_apply (volume : Measure ℂ)]
    change (∫ x : ℂ, ψ x • F x) =
      (volume : Measure ℂ).toTemperedDistribution (SchwartzMap.smulLeftCLM ℂ f ψ)
    rw [Measure.toTemperedDistribution_apply (μ := (volume : Measure ℂ))]
    apply integral_congr_ae
    filter_upwards with x
    rw [SchwartzMap.smulLeftCLM_apply_apply (hfc.hasTemperateGrowth hf), smul_eq_mul, smul_eq_mul]
    exact mul_comm _ _
  rw [← hF]
  exact F.memSobolev

@[simp] theorem compactSourceDistribution_zero :
    compactSourceDistribution (0 : ℂ → ℂ) = 0 := by
  ext1 ψ
  change (volume : Measure ℂ).toTemperedDistribution (SchwartzMap.smulLeftCLM ℂ 0 ψ) = 0
  rw [Measure.toTemperedDistribution_apply (μ := (volume : Measure ℂ))]
  have hT : (fun _ : ℂ => (0 : ℂ)).HasTemperateGrowth := by fun_prop
  rw [← integral_zero (α := ℂ) (μ := (volume : Measure ℂ)) (G := ℂ)]
  apply integral_congr_ae
  filter_upwards with x
  change SchwartzMap.smulLeftCLM ℂ (fun _ : ℂ => 0) ψ x = 0
  rw [SchwartzMap.smulLeftCLM_apply_apply hT]
  exact zero_smul ℂ (ψ x)

private abbrev Index := Fin (Module.finrank ℝ ℂ)
private def direction (i : Index) : ℂ := stdOrthonormalBasis ℝ ℂ i
private def D (i : Index) (g : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ g z (direction i)

private theorem D_smooth (i : Index) {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (D i g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

private theorem D_compact (i : Index) {g : ℂ → ℂ} (hg : HasCompactSupport g) :
    HasCompactSupport (D i g) := hg.fderiv_apply ℝ (direction i)

theorem cutoff_potential_smooth {U : Set ℂ} {V g : ℂ → ℂ}
    (hU : IsOpen U) (hV : ContDiffOn ℝ ∞ V U) (hg : ContDiff ℝ ∞ g)
    (hgU : tsupport g ⊆ U) : ContDiff ℝ ∞ (g * V) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport g
  · exact hg.contDiffAt.mul ((hV z (hgU hz)).contDiffAt (hU.mem_nhds (hgU hz)))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (f := g)).isOpen_compl.mem_nhds hz] with x hx
    simp [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hx]

theorem exists_nested_cutoff {K U : Set ℂ} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ η : ℂ → ℂ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      ∀ z ∈ K, η =ᶠ[𝓝 z] (fun _ => 1) := by
  obtain ⟨P, hP, hKP, hPc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨W, hW, hKW, hWP⟩ := hK.exists_isOpen_closure_subset
    ((hU.inter hP).mem_nhdsSet.mpr fun z hz => ⟨hKU hz, hKP hz⟩)
  obtain ⟨N, hN, hKN, hNW⟩ := hK.exists_isOpen_closure_subset
    (hW.mem_nhdsSet.mpr hKW)
  obtain ⟨b, hbd, _, hbs, hb1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hW (isClosed_closure (s := N)) hNW
  have hbc : HasCompactSupport b := by
    rw [HasCompactSupport, tsupport, hbs]
    exact hPc.of_isClosed_subset isClosed_closure (hWP.trans (inter_subset_right.trans subset_closure))
  let η : ℂ → ℂ := fun z => (b z : ℂ)
  have hηs : tsupport η ⊆ tsupport b :=
    closure_mono (fun z hz hbz => hz (by simp [η, hbz]))
  refine ⟨η, Complex.ofRealCLM.contDiff.comp hbd, hbc.comp_left Complex.ofReal_zero,
    hηs.trans ?_, fun z hz => ?_⟩
  · rw [tsupport, hbs]
    exact hWP.trans inter_subset_left
  · filter_upwards [hN.mem_nhds (hKN hz)] with y hy
    simp [η, (hb1 y).mp (subset_closure hy)]

private theorem laplacian_cutoff_formula (u : 𝓢'(ℂ, ℂ)) {g : ℂ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Δ (smulLeftCLM ℂ g u) =
      smulLeftCLM ℂ g (Δ u) + ∑ i : Index,
        ((2 : ℂ) • smulLeftCLM ℂ (D i g) (∂_{direction i} u) +
          smulLeftCLM ℂ (D i (D i g)) u) := by
  simp only [laplacian_eq_sum (stdOrthonormalBasis ℝ ℂ), map_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ∂_{direction i} (∂_{direction i} (smulLeftCLM ℂ g u)) = _
  have hFirst := distribution_lineDeriv_mul_cutoff u g hg hgc (direction i)
  change ∂_{direction i} (smulLeftCLM ℂ g u) =
    smulLeftCLM ℂ g (∂_{direction i} u) + smulLeftCLM ℂ (D i g) u at hFirst
  have hSecond := distribution_lineDeriv_mul_cutoff (∂_{direction i} u) g hg hgc (direction i)
  change ∂_{direction i} (smulLeftCLM ℂ g (∂_{direction i} u)) =
    smulLeftCLM ℂ g (∂_{direction i} (∂_{direction i} u)) +
      smulLeftCLM ℂ (D i g) (∂_{direction i} u) at hSecond
  have hThird := distribution_lineDeriv_mul_cutoff u (D i g)
    (D_smooth i hg) (D_compact i hgc) (direction i)
  change ∂_{direction i} (smulLeftCLM ℂ (D i g) u) =
    smulLeftCLM ℂ (D i g) (∂_{direction i} u) + smulLeftCLM ℂ (D i (D i g)) u at hThird
  rw [hFirst, LineDeriv.lineDerivOp_add, hSecond, hThird]
  change (smulLeftCLM ℂ g (∂_{direction i} (∂_{direction i} u)) +
    smulLeftCLM ℂ (D i g) (∂_{direction i} u)) +
    (smulLeftCLM ℂ (D i g) (∂_{direction i} u) + smulLeftCLM ℂ (D i (D i g)) u) =
    smulLeftCLM ℂ g (∂_{direction i} (∂_{direction i} u)) +
      ((2 : ℂ) • smulLeftCLM ℂ (D i g) (∂_{direction i} u) +
        smulLeftCLM ℂ (D i (D i g)) u)
  module

private theorem multiply_nested_laplacian
    (u : 𝓢'(ℂ, ℂ)) {g η : ℂ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hOne : ∀ z ∈ tsupport g, η =ᶠ[𝓝 z] (fun _ => 1)) :
    smulLeftCLM ℂ g (Δ (smulLeftCLM ℂ η u)) = smulLeftCLM ℂ g (Δ u) := by
  have hgT := hgc.hasTemperateGrowth hg
  have hηT := hηc.hasTemperateGrowth hη
  have hηg : η * g = g := by
    funext z
    by_cases hz : z ∈ tsupport g
    · simp [(hOne z hz).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hEvD (i : Index) (z : ℂ) (hz : z ∈ tsupport g) :
      D i η =ᶠ[𝓝 z] (0 : ℂ → ℂ) := by
    have hL := hOne z hz
    filter_upwards [hL.eventually_nhds] with w hw
    have hwEq : η =ᶠ[𝓝 w] (fun _ => 1) := hw
    have hDiff := hwEq.fderiv_eq (𝕜 := ℝ)
    simp [D, hDiff]
  have hDg (i : Index) : D i η * g = 0 := by
    funext z
    by_cases hz : z ∈ tsupport g
    · simp [(hEvD i z hz).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hDDg (i : Index) : D i (D i η) * g = 0 := by
    funext z
    by_cases hz : z ∈ tsupport g
    · simp [D, (hEvD i z hz).fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [laplacian_cutoff_formula u hη hηc, map_add,
    smulLeftCLM_smulLeftCLM_apply hηT hgT, hηg, map_sum]
  suffices H : ∀ i : Index, smulLeftCLM ℂ g
      ((2 : ℂ) • smulLeftCLM ℂ (D i η) (∂_{direction i} u) +
        smulLeftCLM ℂ (D i (D i η)) u) = 0 by simp only [H, Finset.sum_const_zero, add_zero]
  intro i
  rw [map_add, map_smul,
    smulLeftCLM_smulLeftCLM_apply ((D_compact i hηc).hasTemperateGrowth (D_smooth i hη)) hgT,
    smulLeftCLM_smulLeftCLM_apply
      ((D_compact i (D_compact i hηc)).hasTemperateGrowth (D_smooth i (D_smooth i hη))) hgT,
    hDg, hDDg]
  rw [show (0 : ℂ → ℂ) = fun _ => (0 : ℂ) from rfl]
  simp

set_option maxHeartbeats 1600000 in
private theorem local_sobolev_gain_one_of_cutoff_sources
    {U : Set ℂ} {u : 𝓢'(ℂ, ℂ)} (hU : IsOpen U) (n : ℕ)
    (ih : ∀ g : ℂ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      MemSobolev (n : ℝ) 2 (smulLeftCLM ℂ g u))
    (hSource : ∀ g : ℂ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      MemSobolev ((n : ℝ)-1) 2 (smulLeftCLM ℂ g (Δ u)))
    (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    MemSobolev ((n : ℝ)+1) 2 (smulLeftCLM ℂ g u) := by
  obtain ⟨η, hη, hηc, hηU, hOne⟩ := exists_nested_cutoff hgc hU hgU
  let v := smulLeftCLM ℂ η u
  have hv : MemSobolev (n : ℝ) 2 v := ih η hη hηc hηU
  have hgT := hgc.hasTemperateGrowth hg
  have hηT := hηc.hasTemperateGrowth hη
  have hηg : η * g = g := by
    funext z
    by_cases hz : z ∈ tsupport g
    · simp [(hOne z hz).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hCut : smulLeftCLM ℂ g v = smulLeftCLM ℂ g u := by
    dsimp only [v]
    rw [smulLeftCLM_smulLeftCLM_apply hηT hgT, hηg]
  have hΔ : smulLeftCLM ℂ g (Δ v) = smulLeftCLM ℂ g (Δ u) :=
    multiply_nested_laplacian u hg hgc hη hηc hOne
  rw [←hCut]
  have hBase : MemSobolev (n : ℝ) 2 (smulLeftCLM ℂ g v) :=
    memSobolev_mul_cutoff n hv hg hgc
  have hL : MemSobolev ((n : ℝ)-1) 2 (Δ (smulLeftCLM ℂ g v)) := by
    rw [laplacian_cutoff_formula v hg hgc,hΔ]
    refine (hSource g hg hgc hgU).add ?_
    apply memSobolev_finset_sum
    intro i _
    have hi := memSobolev_mul_cutoff n hv (D_smooth i hg) (D_compact i hgc)
    have hii := memSobolev_mul_cutoff n hv (D_smooth i (D_smooth i hg))
      (D_compact i (D_compact i hgc))
    have hFormula := distribution_lineDeriv_mul_cutoff v (D i g)
      (D_smooth i hg) (D_compact i hgc) (direction i)
    change ∂_{direction i} (smulLeftCLM ℂ (D i g) v) =
      smulLeftCLM ℂ (D i g) (∂_{direction i} v) + smulLeftCLM ℂ (D i (D i g)) v
      at hFormula
    have hRewrite :
        (2 : ℂ) • smulLeftCLM ℂ (D i g) (∂_{direction i} v) +
          smulLeftCLM ℂ (D i (D i g)) v =
        (2 : ℂ) • ∂_{direction i} (smulLeftCLM ℂ (D i g) v) -
          smulLeftCLM ℂ (D i (D i g)) v := by
      rw [hFormula]
      module
    rw [hRewrite]
    exact (hi.lineDerivOp.smul _).sub (hii.mono (by linarith))
  convert memSobolev_gain_two (hBase.mono (by linarith)) hL using 1
  ring

set_option maxHeartbeats 1600000 in
/-- A distribution solving the local Laplace equation after multiplication
by every actual smooth compact test has arbitrary integer local regularity. -/
theorem local_sobolev_of_forced_cutoff_equation
    {U : Set ℂ} {V F : ℂ → ℂ} {u : 𝓢'(ℂ, ℂ)} (hU : IsOpen U)
    (hV : ContDiffOn ℝ ∞ V U) (hF : ContDiffOn ℝ ∞ F U) (hu : MemSobolev 0 2 u)
    (hEq : ∀ g : ℂ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      smulLeftCLM ℂ g (Δ u) = smulLeftCLM ℂ (g * V) u +
        compactSourceDistribution (g * F)) :
    ∀ (n : ℕ) (g : ℂ → ℂ), ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      MemSobolev (n : ℝ) 2 (smulLeftCLM ℂ g u) := by
  intro n
  induction n with
  | zero =>
    intro g hg hgc _
    exact memSobolev_mul_cutoff 0 (by simpa only [Nat.cast_zero] using hu) hg hgc
  | succ n ih =>
    intro g hg hgc hgU
    rw [Nat.cast_succ]
    apply local_sobolev_gain_one_of_cutoff_sources hU n ih _ g hg hgc hgU
    intro g hg hgc hgU
    rw [hEq g hg hgc hgU]
    have hp := cutoff_potential_smooth hU hV hg hgU
    have hpc : HasCompactSupport (g * V) := hgc.mul_right
    have hSub : tsupport (g * V) ⊆ U := by
      apply (closure_mono ?_).trans hgU
      intro z hz hNull
      exact hz (by simp [hNull])
    exact ((ih (g * V) hp hpc hSub).mono (by linarith)).add
      (compactSourceDistribution_memSobolev (cutoff_potential_smooth hU hF hg hgU)
        hgc.mul_right ((n : ℝ)-1))

/-- Two localized derivatives from an actual L² function and its actual
locally agreeing L² Laplacian, imposing no smoothness on the forcing. -/
theorem local_cutoff_sobolev_two_of_square_integrable_laplacian
    {U : Set ℂ} {u F : 𝓢'(ℂ, ℂ)} (hU : IsOpen U)
    (hu : MemSobolev 0 2 u) (hF : MemSobolev 0 2 F)
    (hEq : ∀ g : ℂ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      smulLeftCLM ℂ g (Δ u) = smulLeftCLM ℂ g F)
    (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    MemSobolev 2 2 (smulLeftCLM ℂ g u) := by
  have h0 (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (_ : tsupport g ⊆ U) :
      MemSobolev ((0 : ℕ) : ℝ) 2 (smulLeftCLM ℂ g u) := by
    simpa using memSobolev_mul_cutoff 0 (by simpa only [Nat.cast_zero] using hu) hg hgc
  have h1 (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
      MemSobolev ((1 : ℕ) : ℝ) 2 (smulLeftCLM ℂ g u) := by
    have h := local_sobolev_gain_one_of_cutoff_sources hU 0 h0 (fun g hg hgc hgU => by
      rw [hEq g hg hgc hgU]
      exact (memSobolev_mul_cutoff 0 (by simpa only [Nat.cast_zero] using hF) hg hgc).mono (by norm_num)) g hg hgc hgU
    simpa using h
  have h := local_sobolev_gain_one_of_cutoff_sources hU 1 h1 (fun g hg hgc hgU => by
    rw [hEq g hg hgc hgU]
    simpa using memSobolev_mul_cutoff 0 (by simpa only [Nat.cast_zero] using hF) hg hgc) g hg hgc hgU
  convert h using 1 <;> norm_num



/-- A weak local potential equation on a planar L² class gives the same class
a smooth representative on a neighborhood of each interior point. -/
theorem local_smooth_representative_of_forced_cutoff_equation
    {U : Set ℂ} {V F : ℂ → ℂ} (f : Lp ℂ 2 (volume : Measure ℂ)) (hU : IsOpen U)
    (hV : ContDiffOn ℝ ∞ V U) (hF : ContDiffOn ℝ ∞ F U)
    (hEq : ∀ g : ℂ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      smulLeftCLM ℂ g (Δ (f : 𝓢'(ℂ, ℂ))) = smulLeftCLM ℂ (g * V) (f : 𝓢'(ℂ, ℂ)) +
        compactSourceDistribution (g * F))
    (x : ℂ) (hx : x ∈ U) :
    ∃ r > 0, Metric.ball x r ⊆ U ∧ ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧
      u =ᵐ[volume.restrict (Metric.ball x r)] (f : ℂ → ℂ) := by
  obtain ⟨g, hg, hgc, hgU, hgOne⟩ := exists_nested_cutoff
    (isCompact_singleton (x := x)) hU (singleton_subset_iff.mpr hx)
  have hgOne' : ∀ᶠ z in 𝓝 x, g z = 1 := hgOne x (mem_singleton x)
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff.mp
    (hgOne'.and (hU.mem_nhds hx))
  have hu : MemSobolev 0 2 (f : 𝓢'(ℂ, ℂ)) :=
    memSobolev_zero_iff.mpr ⟨f, rfl⟩
  have hAll := fun n => local_sobolev_of_forced_cutoff_equation hU hV hF hu hEq n g hg hgc hgU
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hTop : MemLp g ∞ (volume : Measure ℂ) :=
    memLp_top_of_bound hg.continuous.aestronglyMeasurable B (ae_of_all _ hB)
  let v : Lp ℂ 2 (volume : Measure ℂ) := hTop.toLp g • f
  have hv : (v : 𝓢'(ℂ, ℂ)) = smulLeftCLM ℂ g (f : 𝓢'(ℂ, ℂ)) :=
    Lp.toTemperedDistribution_smul_eq (r := 2) (hgc.hasTemperateGrowth hg) hTop f
  obtain ⟨u, hus, hua⟩ := smooth_representative_of_all_sobolev
    (f := v) (fun n => hv.symm ▸ hAll n)
  have hProduct : (v : ℂ → ℂ) =ᵐ[volume] (fun z => g z * f z) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (hTop.toLp g) f, hTop.coeFn_toLp] with z h₁ h₂
    change (hTop.toLp g • f : Lp ℂ 2 volume) z = g z * f z
    rw [h₁]
    change (hTop.toLp g) z • f z = g z * f z
    rw [h₂, smul_eq_mul]
  refine ⟨r, hr, (fun z hz => (hBall (Metric.mem_ball.mp hz)).2), u, hus, ?_⟩
  filter_upwards [ae_restrict_of_ae (hua.trans hProduct),
    ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet] with z hz hb
  simpa only [(hBall (Metric.mem_ball.mp hb)).1, one_mul] using hz

/-- A locally L² Laplacian gives a continuous representative of the same
planar L² function on a neighborhood of each interior point. -/
theorem local_continuous_representative_of_L2_cutoff_equation
    {U : Set ℂ} (f F : Lp ℂ 2 (volume : Measure ℂ)) (hU : IsOpen U)
    (hEq : ∀ g : ℂ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      smulLeftCLM ℂ g (Δ (f : 𝓢'(ℂ, ℂ))) = smulLeftCLM ℂ g (F : 𝓢'(ℂ, ℂ)))
    (x : ℂ) (hx : x ∈ U) :
    ∃ r > 0, Metric.ball x r ⊆ U ∧ ∃ u : ℂ → ℂ, Continuous u ∧
      u =ᵐ[volume.restrict (Metric.ball x r)] (f : ℂ → ℂ) := by
  obtain ⟨g, hg, hgc, hgU, hgOne⟩ := exists_nested_cutoff
    (isCompact_singleton (x := x)) hU (singleton_subset_iff.mpr hx)
  have hgOne' : ∀ᶠ z in 𝓝 x, g z = 1 := hgOne x (mem_singleton x)
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff.mp
    (hgOne'.and (hU.mem_nhds hx))
  have hu : MemSobolev 0 2 (f : 𝓢'(ℂ, ℂ)) :=
    memSobolev_zero_iff.mpr ⟨f, rfl⟩
  have hF : MemSobolev 0 2 (F : 𝓢'(ℂ, ℂ)) := memSobolev_zero_iff.mpr ⟨F,rfl⟩
  have hTwo := local_cutoff_sobolev_two_of_square_integrable_laplacian hU hu hF hEq g hg hgc hgU
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hTop : MemLp g ∞ (volume : Measure ℂ) :=
    memLp_top_of_bound hg.continuous.aestronglyMeasurable B (ae_of_all _ hB)
  let v : Lp ℂ 2 (volume : Measure ℂ) := hTop.toLp g • f
  have hv : (v : 𝓢'(ℂ, ℂ)) = smulLeftCLM ℂ g (f : 𝓢'(ℂ, ℂ)) :=
    Lp.toTemperedDistribution_smul_eq (r := 2) (hgc.hasTemperateGrowth hg) hTop f
  obtain ⟨u, hus, hua⟩ := continuous_representative_of_sobolev_two (f := v) (hv.symm ▸ hTwo)
  have hProduct : (v : ℂ → ℂ) =ᵐ[volume] (fun z => g z * f z) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (hTop.toLp g) f, hTop.coeFn_toLp] with z h₁ h₂
    change (hTop.toLp g • f : Lp ℂ 2 volume) z = g z * f z
    rw [h₁]
    change (hTop.toLp g) z • f z = g z * f z
    rw [h₂, smul_eq_mul]
  refine ⟨r, hr, (fun z hz => (hBall (Metric.mem_ball.mp hz)).2), u, hus, ?_⟩
  filter_upwards [ae_restrict_of_ae (hua.trans hProduct),
    ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet] with z hz hb
  simpa only [(hBall (Metric.mem_ball.mp hb)).1, one_mul] using hz

/-- A distribution solving the local Laplace equation after multiplication
by every actual smooth compact test has arbitrary integer local regularity. -/
theorem local_sobolev_of_cutoff_equation
    {U : Set ℂ} {V : ℂ → ℂ} {u : 𝓢'(ℂ, ℂ)} (hU : IsOpen U)
    (hV : ContDiffOn ℝ ∞ V U) (hu : MemSobolev 0 2 u)
    (hEq : ∀ g : ℂ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      smulLeftCLM ℂ g (Δ u) = smulLeftCLM ℂ (g * V) u) :
    ∀ (n : ℕ) (g : ℂ → ℂ), ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      MemSobolev (n : ℝ) 2 (smulLeftCLM ℂ g u) := by
  exact local_sobolev_of_forced_cutoff_equation hU hV (F := 0) contDiffOn_const hu
    (fun g hg hgc hgU => by simpa using hEq g hg hgc hgU)

/-- A weak local potential equation on a planar L² class gives the same class
a smooth representative on a neighborhood of each interior point. -/
theorem local_smooth_representative_of_cutoff_equation
    {U : Set ℂ} {V : ℂ → ℂ} (f : Lp ℂ 2 (volume : Measure ℂ)) (hU : IsOpen U)
    (hV : ContDiffOn ℝ ∞ V U)
    (hEq : ∀ g : ℂ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      smulLeftCLM ℂ g (Δ (f : 𝓢'(ℂ, ℂ))) = smulLeftCLM ℂ (g * V) (f : 𝓢'(ℂ, ℂ)))
    (x : ℂ) (hx : x ∈ U) :
    ∃ r > 0, Metric.ball x r ⊆ U ∧ ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧
      u =ᵐ[volume.restrict (Metric.ball x r)] (f : ℂ → ℂ) := by
  exact local_smooth_representative_of_forced_cutoff_equation f hU hV (F := 0) contDiffOn_const
    (fun g hg hgc hgU => by simpa using hEq g hg hgc hgU) x hx

end WP.Analysis.WeakElliptic
