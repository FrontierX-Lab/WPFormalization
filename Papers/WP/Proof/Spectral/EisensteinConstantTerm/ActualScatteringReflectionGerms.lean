import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ActualScatteringInitialCoefficient
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalScatteringFunctionalEquation
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalScatteringMeromorphicBound
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The literal initial symmetry and reality of the original meromorphic
scattering graph determine its critical-line analytic coefficient germs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open Filter Set MeasureTheory Matrix
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal ContDiff BigOperators ComplexConjugate
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.DenseCuspZero WP.V5.Stage1.RegularizedHeat.SourceProposal
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ
local notation "M" => Matrix (Fin C.count) (Fin C.count) ℂ

private theorem analyticAt_conjugated_complex_parameter {f : ℂ → ℂ} {s : ℂ}
    (h : AnalyticAt ℂ f (conj s)) : AnalyticAt ℂ (fun z => conj (f (conj z))) s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hNear := (Complex.continuous_conj.continuousAt (x := s)).tendsto.eventually h.eventually_analyticAt
  filter_upwards [hNear] with z hz
  exact differentiableAt_conj_conj_iff.mpr hz.differentiableAt

private theorem meromorphicAt_conjugated_complex_parameter {f : ℂ → ℂ} {s : ℂ}
    (h : MeromorphicAt f (conj s)) : MeromorphicAt (fun z => conj (f (conj z))) s := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  simpa only [smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj] using
    analyticAt_conjugated_complex_parameter hn

private theorem original_initial_eisenstein_conjugate (j : Fin C.count) (s : ℂ) (p : Q) :
    conj (originalInitialEisenstein Γ C j (conj s) p) = originalInitialEisenstein Γ C j s p := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
  simp_rw [original_initialEisenstein_projection]
  rw [Function.LeftInverse.map_tsum _ Complex.continuous_conj Complex.continuous_conj
    Complex.conj_conj]
  congr 1
  funext q
  let y := cuspCosetHeight Γ C j q z
  have hy : 0 < y := UpperHalfPlane.im_pos _
  change conj ((y : ℂ)^(conj s)) = (y : ℂ)^s
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.ofReal_log hy.le, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_conj]

private theorem original_initial_scattering_conjugate (i j : Fin C.count) (s : ℂ) :
    conj (scatteringMatrix Γ C (originalInitialEisenstein Γ C) (conj s) i j) =
      scatteringMatrix Γ C (originalInitialEisenstein Γ C) s i j := by
  unfold scatteringMatrix
  rw [map_sub, ← integral_conj]
  simp_rw [original_initial_eisenstein_conjugate]
  split_ifs <;> simp

set_option maxHeartbeats 3700000 in
-- All finite scattering entries, including the two reflected matrices, use the same graph.
theorem actual_scattering_critical_coefficients_have_analytic_germs
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ ≠ ⊤)
    {T Y : ℝ} (hT : ∀ i, C.height i < T) (hYT : T + 1 ≤ Y)
    (hY : 0 < Y) (hDeep : 1 / (2 * Real.sinh (1 / 4)) < Y)
    (F : Fin C.count → ℂ → V)
    (hF : ∀ i z, (F i z : Q → ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i z T)
    (B : ℂ → M) (hB : ∀ i j, Meromorphic (fun s => B s i j))
    (P : ℂ → Fin C.count → V × V)
    (hGraph : ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, ∀ j, P s j ∈ (laplacian Γ hG).graph)
    (hZero : ∀ s j, (P s j).1 ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep)
    (hForce : ∀ s j, (P s j).2 = (s * (1 - s)) • (P s j).1 - F j s -
      ∑ i, B s i j • F i (1 - s))
    (s : ℂ) (hs : s.re = 1 / 2) (i j : Fin C.count) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ (fun z => B z i j) =ᶠ[𝓝[≠] s] g := by
  let a : ℂ := 2
  let Φ := scatteringMatrix Γ C (originalInitialEisenstein Γ C)
  have ha : ∀ᶠ z in 𝓝 a, 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num [a])
  have hInit : B =ᶠ[𝓝[≠] a] Φ := by
    filter_upwards [hGraph a, ha.filter_mono nhdsWithin_le_nhds] with z hz hRe
    ext k l
    exact (actual_graph_initial_scattering_coefficient Γ C hG hArea l hT hYT hY hDeep z hRe
      (fun k => B z k l) F hF (P z l) (hz l) (hZero z l) (hForce z l) k).symm
  have hSymEq (z : ℂ) : (fun t => (B t)ᵀ) =ᶠ[𝓝[≠] z] B := by
    have hEach (k l : Fin C.count) : (fun t => B t l k) =ᶠ[𝓝[≠] z] (fun t => B t k l) := by
      let D (t : ℂ) := B t l k - B t k l
      have hD : MeromorphicOn D univ := fun t _ => (hB l k t).sub (hB k l t)
      have hSame : D =ᶠ[𝓝[≠] a] 0 := by
        filter_upwards [hInit,ha.filter_mono nhdsWithin_le_nhds] with t ht hRe
        change B t l k - B t k l = 0
        rw [ht]
        change scatteringMatrix Γ C (originalInitialEisenstein Γ C) t l k -
          scatteringMatrix Γ C (originalInitialEisenstein Γ C) t k l = 0
        exact sub_eq_zero.mpr (original_initial_scattering_symmetric_of_initial Γ C l k
          (originalInitialEisenstein Γ C) (original_initial_eisenstein_identification Γ C) t hRe)
      have h₀ := meromorphicOrderAt_eq_top_iff.mpr hSame
      exact (meromorphicOrderAt_eq_top_iff.mp (hD.meromorphicOrderAt_eq_top_of_isPreconnected
        isPreconnected_univ (mem_univ a) (mem_univ z) h₀)).mono fun _ ht => sub_eq_zero.mp ht
    have he := eventually_all.mpr fun k => eventually_all.mpr (hEach k)
    exact he.mono fun t ht => Matrix.ext (ht · ·)
  let H := Complex.conjCLE.toHomeomorph
  have hConj : Tendsto (conj : ℂ → ℂ) (𝓝[≠] a) (𝓝[≠] a) := by
    change map H (𝓝[≠] a) ≤ 𝓝[≠] a
    rw [H.map_punctured_nhds_eq]
    have hFixed : H a = a := by
      change conj ((2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ)
      exact Complex.conj_ofReal 2
    rw [hFixed]
  have hRealEq (z : ℂ) :
      (fun t => B (conj t)) =ᶠ[𝓝[≠] z] (fun t => (B t).map conj) := by
    have hEach (k l : Fin C.count) :
        (fun t => B (conj t) k l) =ᶠ[𝓝[≠] z] (fun t => conj (B t k l)) := by
      let D (t : ℂ) := conj (B (conj t) k l) - B t k l
      have hD : MeromorphicOn D univ := fun t _ =>
        (meromorphicAt_conjugated_complex_parameter (hB k l (conj t))).sub (hB k l t)
      have hSame : D =ᶠ[𝓝[≠] a] 0 := by
        filter_upwards [hInit, hConj.eventually hInit] with t ht hc
        change conj (B (conj t) k l) - B t k l = 0
        rw [ht, hc]
        change conj (scatteringMatrix Γ C (originalInitialEisenstein Γ C) (conj t) k l) -
          scatteringMatrix Γ C (originalInitialEisenstein Γ C) t k l = 0
        exact sub_eq_zero.mpr (original_initial_scattering_conjugate Γ C k l t)
      have h₀ := meromorphicOrderAt_eq_top_iff.mpr hSame
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp
        (hD.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
          (mem_univ a) (mem_univ z) h₀)] with t ht
      simpa only [Complex.conj_conj] using congrArg conj (sub_eq_zero.mp ht)
    have he := eventually_all.mpr fun k => eventually_all.mpr (hEach k)
    exact he.mono fun t ht => Matrix.ext (ht · ·)
  exact scattering_entries_analytic_germ_of_reflection B hB
    (original_scattering_coefficients_mul_reflected_eventually Γ C hG hArea hT hYT hY hDeep
      F hF B hB P hGraph hZero hForce) hSymEq hRealEq s hs i j

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
