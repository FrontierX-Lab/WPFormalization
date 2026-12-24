import Papers.WP.Proof.Spectral.OperatorFormCore.ApproximateSpectrum
import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-! Compactness of approximate eigensequences forces discrete spectrum. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set
open scoped Topology

namespace WP.V5.Spectral.OperatorFormCore

open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof (mem_eigenspace_iff)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem isClosed_eigenspace_of_isClosed (A : H →ₗ.[ℂ] H)
    (hClosed : A.IsClosed) (value : ℝ) : IsClosed (eigenspace A value : Set H) := by
  have : (eigenspace A value : Set H) = (fun x : H => (x, (value : ℂ) • x)) ⁻¹' A.graph := by
    ext x
    rw [mem_preimage, SetLike.mem_coe, mem_eigenspace_iff, SetLike.mem_coe, A.mem_graph_iff]
    constructor
    · rintro ⟨hx, he⟩
      exact ⟨⟨x, hx⟩, rfl, he⟩
    · rintro ⟨⟨y, hy⟩, rfl, he⟩
      exact ⟨hy, he⟩
  rw [this]
  exact hClosed.preimage (continuous_id.prodMk (continuous_const.smul continuous_id))

omit [CompleteSpace H] in
private theorem mem_eigenspace_of_tendsto_residual (A : H →ₗ.[ℂ] H)
    (hClosed : A.IsClosed) (value : ℝ) (u : ℕ → A.domain) {x : H}
    (hU : Tendsto (fun n => (u n : H)) atTop (𝓝 x))
    (hR : Tendsto (fun n => A (u n) - (value : ℂ) • (u n : H)) atTop (𝓝 0)) :
    x ∈ eigenspace A value := by
  have hAU : Tendsto (fun n => A (u n)) atTop (𝓝 ((value : ℂ) • x)) := by
    have h := hR.add (hU.const_smul (value : ℂ))
    simpa only [zero_add, sub_add_cancel] using h
  have hGraph := hClosed.mem_of_tendsto (hU.prodMk_nhds hAU)
    (Eventually.of_forall fun n => A.mem_graph (u n))
  obtain ⟨w, hw, hAw⟩ := A.mem_graph_iff.mp hGraph
  change (w : H) = x at hw
  change A w = (value : ℂ) • x at hAw
  subst x
  exact (mem_eigenspace_iff A value w).mpr ⟨w.property, hAw⟩

private theorem norm_inner_left_le_of_small_residual (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) {value w : ℝ} (hNe : w ≠ value)
    {x : H} (hX : x ∈ eigenspace A value) (u : A.domain) {ε : ℝ}
    (hR : ‖A u - (w : ℂ) • (u : H)‖ ≤ ε * |w - value|) :
    ‖inner ℂ x (u : H)‖ ≤ ε * ‖x‖ := by
  obtain ⟨hxd, hxe⟩ := (mem_eigenspace_iff A value x).mp hX
  have hFormal : A.IsFormalAdjoint A := by
    have h := A.adjoint_isFormalAdjoint hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
    exact h
  have he := hFormal ⟨x, hxd⟩ u
  change inner ℂ (A ⟨x, hxd⟩) (u : H) = inner ℂ x (A u) at he
  rw [hxe, inner_smul_left, Complex.conj_ofReal] at he
  have hEq : inner ℂ x (A u - (w : ℂ) • (u : H)) =
      (((value - w : ℝ) : ℂ)) * inner ℂ x (u : H) := by
    rw [inner_sub_right, ← he, inner_smul_right, Complex.ofReal_sub]
    ring
  have hh := norm_inner_le_norm (𝕜 := ℂ) x (A u - (w : ℂ) • (u : H))
  rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm value w] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_left hR (norm_nonneg x))
  have hPos : 0 < |w - value| := abs_pos.mpr (sub_ne_zero.mpr hNe)
  apply le_of_mul_le_mul_left _ hPos
  calc
    _ ≤ ‖x‖ * (ε * |w - value|) := hb
    _ = _ := by ring

/-- If every unit approximate eigensequence at a real spectral value admits a
strongly convergent subsequence, the value is an isolated finite eigenvalue. -/
theorem isIsolatedFiniteMultiplicityEigenvalue_of_compact_approximate_sequences
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hClosed : A.IsClosed)
    {value : ℝ} (hSpec : value ∈ realSpectrum A)
    (hCompact : ∀ u : ℕ → A.domain, (∀ n, ‖(u n : H)‖ = 1) →
      Tendsto (fun n => A (u n) - (value : ℂ) • (u n : H)) atTop (𝓝 0) →
      ∃ x : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => (u (φ n) : H)) atTop (𝓝 x)) :
    IsIsolatedFiniteMultiplicityEigenvalue A value := by
  let W := eigenspace A value
  let S := {x : H | x ∈ W ∧ ‖x‖ = 1}
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεLim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hSubseq (u : ℕ → A.domain) (hu : ∀ n, ‖(u n : H)‖ = 1)
      (hr : Tendsto (fun n => A (u n) - (value : ℂ) • (u n : H)) atTop (𝓝 0)) :
      ∃ x ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => (u (φ n) : H)) atTop (𝓝 x) := by
    obtain ⟨x, φ, hm, hx⟩ := hCompact u hu hr
    refine ⟨x, ⟨mem_eigenspace_of_tendsto_residual A hClosed value (u ∘ φ) hx
      (hr.comp hm.tendsto_atTop), ?_⟩, φ, hm, hx⟩
    have hULim : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 ‖x‖) := by
      simpa only [hu] using hx.norm
    exact tendsto_nhds_unique hULim tendsto_const_nhds
  choose u hu hr using fun n =>
    exists_unit_residual_lt_of_mem_realSpectrum A hA hClosed hSpec (hε n)
  have hr₀ : Tendsto (fun n => A (u n) - (value : ℂ) • (u n : H)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hr n).le) hεLim)
  obtain ⟨u₀, hu₀, _, _, _⟩ := hSubseq u hu hr₀
  have hEigen : IsEigenvalue A value := by
    intro h
    have hU₀ : u₀ = 0 := by simpa only [W, h, Submodule.mem_bot] using hu₀.1
    have hOne := hu₀.2
    rw [hU₀, norm_zero] at hOne
    exact zero_ne_one hOne
  have hClosedW : IsClosed (W : Set H) := isClosed_eigenspace_of_isClosed A hClosed value
  have hCS : IsCompact S := IsSeqCompact.isCompact (by
    intro z hz
    have hEig (n : ℕ) := (mem_eigenspace_iff A value (z n)).mp (hz n).1
    let w (n : ℕ) : A.domain := ⟨z n, (hEig n).1⟩
    have hR : Tendsto (fun n => A (w n) - (value : ℂ) • (w n : H)) atTop (𝓝 0) := by
      have hh (n : ℕ) : A (w n) - (value : ℂ) • (w n : H) = 0 :=
        sub_eq_zero.mpr (hEig n).2
      simpa only [hh] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : H)) atTop (𝓝 0))
    exact hSubseq w (fun n => (hz n).2) hR)
  have hFD : FiniteDimensional ℂ W := by
    apply FiniteDimensional.of_isCompact_closedBall₀ ℂ zero_lt_one
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    let F (p : ℝ × H) : H := (p.1 : ℂ) • p.2
    let K : Set H := F '' (Icc (0 : ℝ) 1 ×ˢ S)
    have hK : IsCompact K :=
      (isCompact_Icc.prod hCS).image ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd)
    have hBall : ((↑) : W → H) '' closedBall (0 : W) 1 = (W : Set H) ∩ closedBall 0 1 := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨v.property, ?_⟩
        rw [mem_closedBall, dist_zero_right] at hv ⊢
        exact hv
      · rintro ⟨hx, hxB⟩
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        rw [mem_closedBall, dist_zero_right] at hxB ⊢
        exact hxB
    rw [hBall]
    apply hK.of_isClosed_subset (hClosedW.inter isClosed_closedBall)
    rintro x ⟨hx, hxB⟩
    by_cases hX : x = 0
    · subst x
      exact ⟨(0, u₀), ⟨⟨le_rfl, zero_le_one⟩, hu₀⟩, by simp [F]⟩
    · let a : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
      have hPos := norm_pos_iff.mpr hX
      have ha : ‖a‖ = ‖x‖⁻¹ :=
        (Complex.norm_real _).trans (abs_of_nonneg (inv_nonneg.mpr hPos.le))
      have hUnit : ‖a • x‖ = 1 := by rw [norm_smul, ha, inv_mul_cancel₀ hPos.ne']
      refine ⟨(‖x‖, a • x), ⟨⟨norm_nonneg x, by rwa [mem_closedBall, dist_zero_right] at hxB⟩,
        ⟨W.smul_mem a hx, hUnit⟩⟩, ?_⟩
      change (‖x‖ : ℂ) • a • x = x
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hPos.ne', Complex.ofReal_one, one_smul]
  refine ⟨hEigen, hFD, ?_⟩
  let E := realSpectrum A \ {value}
  by_cases hCl : value ∈ closure E
  · obtain ⟨w, hw, hwLim⟩ := mem_closure_iff_seq_limit.mp hCl
    have hwNe (n : ℕ) : w n ≠ value := (hw n).2
    let δ (n : ℕ) := ε n * min 1 |w n - value|
    have hδ (n : ℕ) : 0 < δ n :=
      mul_pos (hε n) (lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr (hwNe n))))
    have hδ₁ (n : ℕ) : δ n ≤ ε n := by
      simpa only [δ, mul_one] using mul_le_mul_of_nonneg_left
        (min_le_left 1 |w n - value|) (hε n).le
    have hδ₂ (n : ℕ) : δ n ≤ ε n * |w n - value| :=
      mul_le_mul_of_nonneg_left (min_le_right 1 _) (hε n).le
    choose z hzUnit hzR using fun n => exists_unit_residual_lt_of_mem_realSpectrum A hA hClosed
      (hw n).1 (hδ n)
    have hZ : Tendsto (fun n => A (z n) - (w n : ℂ) • (z n : H)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hzR n).le.trans (hδ₁ n)) hεLim)
    have hMove : Tendsto (fun n => ((w n - value : ℝ) : ℂ) • (z n : H)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have h := (hwLim.sub_const value).norm
      have hNorm (n : ℕ) : ‖((w n - value : ℝ) : ℂ) • (z n : H)‖ = |w n - value| := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hzUnit, mul_one]
      simpa only [hNorm, Real.norm_eq_abs, sub_self, abs_zero] using h
    have hZ' : Tendsto (fun n => A (z n) - (value : ℂ) • (z n : H)) atTop (𝓝 0) := by
      convert hZ.add hMove using 1
      · ext n
        simp only [Complex.ofReal_sub, sub_smul]
        abel
      · simp
    obtain ⟨x, hx, φ, hφ, hX⟩ := hSubseq z hzUnit hZ'
    have hIn (n : ℕ) : ‖inner ℂ x (z n : H)‖ ≤ ε n * ‖x‖ :=
      norm_inner_left_le_of_small_residual A hA (hwNe n) hx.1 (z n) ((hzR n).le.trans (hδ₂ n))
    have hI : Tendsto (fun n => inner ℂ x (z n : H)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) hIn (by simpa using hεLim.mul_const ‖x‖))
    have hX' : Tendsto (fun n => inner ℂ x (z (φ n) : H)) atTop (𝓝 (inner ℂ x x)) :=
      tendsto_const_nhds.inner hX
    have hZero : inner ℂ x x = 0 := tendsto_nhds_unique hX' (hI.comp hφ.tendsto_atTop)
    have hx₀ : x = 0 := inner_self_eq_zero.mp hZero
    have hOne := hx.2
    rw [hx₀, norm_zero] at hOne
    exact (zero_ne_one hOne).elim
  · have hN : (closure E)ᶜ ∈ 𝓝 value := isClosed_closure.isOpen_compl.mem_nhds hCl
    obtain ⟨radius, hr, hBall⟩ := Metric.mem_nhds_iff.mp hN
    refine ⟨radius, hr, ?_⟩
    ext w
    constructor
    · rintro ⟨hw, hI⟩
      by_contra hn
      have hNot := hBall (by simpa [Real.ball_eq_Ioo] using hI : w ∈ ball value radius)
      exact hNot (subset_closure ⟨hw, hn⟩)
    · rintro rfl
      exact ⟨hSpec, by constructor <;> linarith⟩

end WP.V5.Spectral.OperatorFormCore
