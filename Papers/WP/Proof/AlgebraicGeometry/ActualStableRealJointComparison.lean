import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry
import Papers.WP.Proof.Geometry.Bridge
import Papers.WP.Proof.Statements.StringFlow
import Papers.WP.Proof.Volumes.PositiveConvolutionProof
import Papers.WP.Proof.Statements.TerminalBounds
import Papers.WP.Proof.Comparison.TerminalWeighted
import Papers.WP.Proof.Statements.LowerComparison
import Papers.WP.Proof.Statements.UpperComparison
import Papers.WP.Proof.Statements.HarmonicComparison

/-! The harmonic comparison for the joint geometric realization. The pure numbers,
mixed brackets and cusp coefficients below use one and the same realization. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open WP.External

/-- The normalization (4.3) uses the geometric pure intersection. -/
theorem joint_pure_normalization (g : ℕ) (d : List ℕ) :
    pureC jointTheory g d =
      (4 : ℝ)^g * (d.map (fun k => (oddFactorial k : ℝ))).prod /
      (3^(complexity g d.length) * Real.Gamma (complexity g d.length)) *
      geometricPsi g (d.map Int.ofNat) := rfl

theorem joint_primitive_bounds (g : ℕ) (d : List ℕ) (hg : 1 ≤ g)
    (hn : 1 ≤ d.length) (hd : ∀ k ∈ d, 0 < k) (hdim : d.sum = dimension g d.length) :
    1/6 ≤ pureC jointTheory g d ∧ pureC jointTheory g d ≤ 1 :=
  primitive_bounds jointTheory g d hg hn hd hdim

/-- The mixed transform (4.4) for the actual cohomological bracket. -/
theorem joint_mixed_transform (g n : ℕ) (d : Fin n → ℕ) (hs : Stable g n)
    (hd : ∑ i, d i ≤ dimension g n) :
    geometricBracket (cohomologyData g n) d /
      ((4 : ℝ)^(List.ofFn d).sum * (2*Real.pi^2)^(deficit g (List.ofFn d))) =
      ((List.ofFn d).map (fun k => (oddFactorial k : ℝ))).prod *
      ∑ l ∈ backgrounds (deficit g (List.ofFn d)),
        geometricPsi g ((List.ofFn d ++ backgroundDegrees l).map Int.ofNat) *
        ∏ i : Fin (deficit g (List.ofFn d)),
          (((-1 : ℝ)^(i.val+2)/(i.val+1).factorial)^(l i))/(l i).factorial := by
  have he := WP.Geometry.geometricBracket_eq_model jointTheory
    jointGeometry.toIntersectionRealization g n d hs hd
  rw [joint_intersection.2] at he
  rw [he]
  exact mixed_transform jointTheory g (List.ofFn d)
    (by simpa only [List.length_ofFn] using hs)
    (by simpa only [List.sum_ofFn, List.length_ofFn] using hd)

/-- The finite shifted sum (4.5) on stable tuples of admissible degree. -/
theorem joint_shifted (g : ℕ) (d : List ℕ) (Y : ℝ)
    (hs : Stable g d.length) (hd : d.sum ≤ dimension g d.length) :
    shifted jointTheory g d Y =
      (d.map (fun k => (oddFactorial k : ℝ))).prod *
      ∑ l ∈ backgrounds (deficit g d),
        geometricPsi g ((d ++ backgroundDegrees l).map Int.ofNat) *
        (∏ i : Fin (deficit g d),
          (-(iteratedDeriv (i.val+2) X Y).re)^(l i)/(l i).factorial) /
        a Y ^ (complexity g d.length + ∑ i, l i) := by
  rw [shifted, ite_eq_left ⟨hs,hd⟩]
  rfl

theorem joint_normalized (g : ℕ) (d : List ℕ) (Y : ℝ) (hY : Y < y₀) :
    normalized jointTheory g d Y =
      a Y^(complexity g d.length) * r Y^(deficit g d) * shifted jointTheory g d Y := by
  rw [normalized, ite_eq_right hY.ne]

/-- At the excluded unstable indices the generating series has zero coefficient. -/
theorem joint_cusp_series (g : ℕ) (x : ℂ) :
    Phi jointTheory g x =
      ∑' n : ℕ, ((if Stable g n then measuredCusp g n else 0 : ℝ) : ℂ) /
        (2*Real.pi^2 : ℂ)^(dimension g n) * x^n/n.factorial := by
  unfold Phi
  apply tsum_congr
  intro n
  by_cases hs : Stable g n
  · rw [ite_eq_left hs, ← joint_identifier.2.2.2.2.2.1,
        WP.Geometry.cuspVolume_eq_volumeModel jointTheory jointGeometry g n hs]
  · have hz : volumeModel jointTheory g n = 0 := by
      simp [volumeModel, mixedBracket, shifted, hs]
    rw [ite_eq_right hs,hz]

/-- The full complex derivative in (4.7), including the stable zero-marked case. -/
theorem joint_string_flow (g n : ℕ) (hs : Stable g n)
    (Y : ℝ) (hY : Y ∈ Set.Ico 0 y₀) :
    (shifted jointTheory g (List.replicate n 0) Y : ℂ) =
      iteratedDeriv n (Phi jointTheory g) (XR Y : ℂ) := by
  have hx : XR Y ∈ Set.Ico 0 xCritical := by
    refine ⟨XR_nonneg_interior Y hY,?_⟩
    exact XR_strictMonoOn (show Y ∈ Set.Iic y₀ from hY.2.le) (by simp) hY.2
  rw [WP.PositiveConvolution.Phi_iteratedDeriv_ofReal jointTheory g n hs _ hx,
    WP.Analysis.inverseY_eq_of_root _ Y hY.2.le rfl]

/-- Weighted DVV after summing the background of prescribed total deficit. -/
theorem joint_background_dvv (g p : ℕ) (d : List ℤ)
    (hd : ∀ j ∈ d, 0 ≤ j) (hh : 2 ≤ complexity g (d.length + 1))
    {N : ℕ} (B k : ℕ) (hk : k ≤ B) (t : Fin N → ℝ) :
    finiteBackgroundAmplitude jointTheory g ((p : ℤ) :: d) B k t =
      finiteBackgroundChildren jointTheory g p d B k t +
        finiteBackgroundMerges jointTheory g p d B k t :=
  finiteBackgroundAmplitude_dvv jointTheory g p d hd hh B k hk t

/-- Raising the pivot past the deficit gives zero. Within the deficit the
kernel equation and its finite inverse hold also at the critical endpoint. -/
theorem joint_pivot_kernel (g p : ℕ) (d : List ℕ) (Y : ℝ)
    (hh : 2 ≤ complexity g (d.length + 1))
    (hd : (p :: d).sum ≤ dimension g (d.length + 1)) (hY : Y ∈ Set.Icc 0 y₀) :
    (∀ s : ℕ, deficit g (p :: d) < s → normalized jointTheory g ((p+s) :: d) Y = 0) ∧
    (∀ s : ℕ, s ≤ deficit g (p :: d) →
      (∑ j ∈ Finset.range (deficit g (p :: d)-s+1), realCoeff (barK Y) j *
        normalized jointTheory g ((p+(s+j)) :: d) Y) =
        normalizedChildren jointTheory g (p+s) (d.map Int.ofNat) Y) ∧
    normalized jointTheory g (p :: d) Y =
      ∑ l ∈ Finset.range (deficit g (p :: d)+1), theta Y l *
        normalizedChildren jointTheory g (p+l) (d.map Int.ofNat) Y := by
  refine ⟨?_, normalized_kernel_operator jointTheory g p d Y hh hd hY,
    normalized_positive_convolution jointTheory g p d Y hh hd hY⟩
  intro s hs
  apply normalized_excess
  simp only [deficit, List.length_cons, List.sum_cons] at hs ⊢
  omega

theorem joint_positive_recursion (g pivot : ℕ) (d : List ℕ) (Y : ℝ)
    (hh : 2 ≤ complexity g (d.length + 1))
    (hd : (pivot :: d).sum ≤ dimension g (d.length + 1)) (hY : Y ∈ Set.Icc 0 y₀) :
    normalized jointTheory g (pivot :: d) Y = positiveRHS jointTheory g pivot d Y :=
  positive_recursion jointTheory g pivot d Y hh hd hY

theorem joint_initial_amplitudes (Y : ℝ) (hY : Y ∈ Set.Icc 0 y₀) :
    normalized jointTheory 0 [0,0,0] Y = 1 ∧ normalized jointTheory 1 [1] Y = 1/8 ∧
    normalized jointTheory 1 [0] Y = theta Y 1/8 :=
  initial_amplitudes jointTheory Y hY

theorem joint_pure_zero_bounds (g : ℕ) (d : List ℕ)
    (hs : Stable g d.length) (hdim : d.sum = dimension g d.length) :
    (1/6 : ℝ)*(2/3 : ℝ)^(d.count 0) ≤ pureC jointTheory g d ∧
      pureC jointTheory g d ≤ (2 : ℝ)^(d.count 0) :=
  pureC_zero_bounds jointTheory g d hs hdim

/-- The critical amplitude and its normalized ratio, with the extra degree-two marks. -/
theorem joint_pi_amplitude (g : ℕ) (d : List ℕ)
    (hs : Stable g d.length) (hd : d.sum ≤ dimension g d.length) :
    normalized jointTheory g d y₀ =
      (3 : ℝ)^(deficit g d) * (d.map (fun k => (oddFactorial k : ℝ))).prod *
        geometricPsi g ((d ++ List.replicate (deficit g d) 2).map Int.ofNat) /
        (deficit g d).factorial ∧
    ratio jointTheory g d y₀ = pureC jointTheory g (d ++ List.replicate (deficit g d) 2) := by
  refine ⟨?_, endpoint_normalization_general jointTheory g d hs hd⟩
  rw [normalized, ite_eq_left rfl, ite_eq_left ⟨hs,hd⟩]
  rfl

theorem joint_pi_comparison (g : ℕ) (d : List ℕ) (hn : 1 ≤ d.length)
    (Y : ℝ) (hY : Y ∈ Set.Icc 0 y₀) :
    normalized jointTheory g d y₀ ≤ normalized jointTheory g d Y :=
  normalized_pi_le jointTheory g d hn Y hY

theorem joint_pi_lower : ∃ B : ℝ, 1 ≤ B ∧
    ∀ g : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length →
    d.sum ≤ dimension g d.length → ∀ Y ∈ Set.Icc 0 y₀,
      pureC jointTheory g (d ++ List.replicate (deficit g d) 2) *
        (3/(5*B))^(deficit g d) ≤ ratio jointTheory g d Y := by
  obtain ⟨B,hB,h⟩ := ratio_pi_uniform_lower
  refine ⟨B,hB,?_⟩
  intro g d hn hs hd Y hY
  rw [← (joint_pi_amplitude g d hs hd).2]
  exact h jointTheory g d hn hs hd Y hY

theorem joint_global_upper : ∃ C : ℝ, 0 < C ∧
    ∀ g : ℕ, ∀ d : List ℕ, Stable g d.length → d.sum ≤ dimension g d.length →
      ∀ Y ∈ Set.Icc 0 y₀, ratio jointTheory g d Y ≤ Real.exp (C*complexity g d.length) :=
  WP.Analysis.ratio_uniform_global_upper jointTheory

theorem joint_terminal_bounds :
    ∃ cψ Cψ c C : ℝ, 0 < cψ ∧ 0 < Cψ ∧ 0 < c ∧ 0 < C ∧
    (∀ g : ℕ, ∀ d : List ℕ, Stable g d.length → d.sum = dimension g d.length →
      cψ*(2/3 : ℝ)^(zeros d) ≤ pureC jointTheory g d ∧
      pureC jointTheory g d ≤ Cψ*2^(zeros d)) ∧
    (∀ g : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length →
      d.sum ≤ dimension g d.length → ∀ Y ∈ Set.Icc 0 y₀,
        (Terminal g d → c*Real.exp (-C*zeros d) ≤ ratio jointTheory g d Y) ∧
        ratio jointTheory g d Y ≤ Real.exp (C*complexity g d.length)) :=
  terminal_bounds jointTheory

theorem joint_terminal_weighted (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ g : ℕ, ∀ d : List ℕ,
      1 ≤ d.length → Stable g d.length → d.sum ≤ dimension g d.length →
      Terminal g d → ∀ Y ∈ Set.Icc 0 y₀,
        ratio jointTheory g d Y / clippedWeight c d ≤ K :=
  terminal_weighted_ratio_bounded jointTheory c hc

theorem joint_comparison_lower :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ g : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length →
    d.sum ≤ dimension g d.length → ∀ Y ∈ Set.Icc 0 y₀,
      c*Real.exp (-C*(zeros d+Real.log (complexity g d.length + 1))*
        Real.log (complexity g d.length + 1)) ≤ ratio jointTheory g d Y :=
  comparison_lower jointTheory

theorem joint_comparison_upper :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Set.Ioc 0 c₀, ∃ C : ℝ, 0 < C ∧
      ∀ g : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length →
      d.sum ≤ dimension g d.length → ∀ Y ∈ Set.Icc 0 y₀,
        ratio jointTheory g d Y ≤
          C*clippedWeight c d*Real.exp (C*Real.sqrt (complexity g d.length)) :=
  comparison_upper jointTheory

theorem joint_weighted_upper :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Set.Ioc 0 c₀, ∃ C : ℝ, 0 < C ∧
      ∀ g : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length →
      d.sum ≤ dimension g d.length → ∀ Y ∈ Set.Icc 0 y₀,
        ratio jointTheory g d Y / clippedWeight c d ≤
          C*Real.exp (C*Real.sqrt (complexity g d.length)) := by
  obtain ⟨c₀,hc₀,h⟩ := joint_comparison_upper
  refine ⟨c₀,hc₀,?_⟩
  intro c hc
  obtain ⟨C,hC,hU⟩ := h c hc
  refine ⟨C,hC,?_⟩
  intro g d hn hs hd Y hY
  apply (div_le_iff₀ (clippedWeight_pos c d)).2
  rw [mul_right_comm C]
  exact hU g d hn hs hd Y hY

theorem joint_harmonic_comparison (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, ∀ d : List ℕ, d.length = n → Stable g n →
    d.sum ≤ dimension g n → ∀ Y ∈ Set.Icc 0 y₀,
      -C*(Real.log (complexity g n+1))^2 ≤ Real.log (ratio jointTheory g d Y) ∧
      Real.log (ratio jointTheory g d Y) ≤ C*Real.sqrt (complexity g n) :=
  harmonic_comparison jointTheory n hn

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
