import Papers.WP.Proof.Spectral.EisensteinConstantTerm.GraphHorocycleAverage
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalScatteringDeepReadout
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ZeroMeanAtlasSubspace
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompleteFormResidual

/-! The exact outgoing coefficient is the meromorphic graph average at the original height one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff MatrixGroups UpperHalfPlane ENNReal BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.DenseCuspZero
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

/-- The original horocycle graph functional extracts the same continued outgoing coefficient
after removing the literal Kronecker term. -/
theorem exists_original_scattering_average_germ
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ ≠ ⊤)
    {E : Fin C.count → ℂ → Q → ℂ} (hE : EisensteinIdentification Γ C E)
    (i j : Fin C.count) {T Y : ℝ} (hT : ∀ l, C.height l < T)
    (hYT : T + 1 ≤ Y) (hY : 0 < Y) (hDeep : 1 / (2 * Real.sinh (1 / 4)) < Y)
    (hCut : ∀ l s (t : ℝ), t ∈ Icc 0 1 →
      originalIncomingCuspWave Γ C l s T
        (Cusps.horocyclePoint Γ (C.scaling i) t ⟨1, by norm_num⟩) = 0)
    (β : ℂ → Fin C.count → ℂ) (hβ : Meromorphic (fun s => β s i))
    (P : ℂ → V × V) (hP : Meromorphic P)
    (hPgraph : ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, P s ∈ (laplacian Γ hG).graph)
    (hPzero : ∀ s, (P s).1 ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep)
    (hRight : ∀ᶠ s in 𝓝 (1 + Complex.I : ℂ),
      ((P s).1 : Q → ℂ) =ᵐ[μ] (E j s - originalIncomingCuspWave Γ C j s T -
        ∑ l, β s l • originalIncomingCuspWave Γ C l (1 - s) T)) :
    ∃ L : (V × V) →L[ℂ] ℂ,
      (∀ (r : V × V), r ∈ (laplacian Γ hG).graph → ∀ u : Q → ℂ, Continuous u →
        u =ᵐ[μ] (r.1 : Q → ℂ) →
        L r = ∫ t in Icc (0 : ℝ) 1, u (Cusps.horocyclePoint Γ (C.scaling i) t ⟨1, by norm_num⟩)) ∧
      ∃ r : ℝ, 0 < r ∧
        (∀ s ∈ ball (1 + Complex.I) r, 1 < s.re → scatteringMatrix Γ C E s i j = β s i) ∧
        ∀ s₀ : ℂ, (fun s => L (P s) - if i = j then 1 else 0) =ᶠ[𝓝[≠] s₀]
          (fun s => β s i) := by
  classical
  let A := laplacian Γ hG
  let y₁ : {y : ℝ // 0 < y} := ⟨1, by norm_num⟩
  obtain ⟨K, hK⟩ := exists_actual_graph_horocycle_average Γ hG hArea (C.scaling i) y₁
  obtain ⟨L, hL, _⟩ := exists_extension_norm_eq A.graph K
  have hEval (r : V × V) (hr : r ∈ A.graph) (u : Q → ℂ) (hu : Continuous u)
      (hU : u =ᵐ[μ] (r.1 : Q → ℂ)) :
      L r = ∫ t in Icc (0 : ℝ) 1, u (Cusps.horocyclePoint Γ (C.scaling i) t y₁) := by
    let r' : A.graph := ⟨r, hr⟩
    exact (hL r').trans (hK r' u hu hU)
  let a : ℂ := 1 + Complex.I
  have hA : a.re = 1 := by simp [a, Complex.add_re]
  have hN : ∀ᶠ s in 𝓝 a, s ≠ a → P s ∈ A.graph ∧
      ((P s).1 : Q → ℂ) =ᵐ[μ] (E j s - originalIncomingCuspWave Γ C j s T -
        ∑ l, β s l • originalIncomingCuspWave Γ C l (1 - s) T) := by
    have hg := eventually_nhdsWithin_iff.mp (hPgraph a)
    filter_upwards [hg, hRight] with s hs hr hne
    exact ⟨hs (by simpa only [mem_compl_iff, mem_singleton_iff] using hne), hr⟩
  obtain ⟨r, hr, hBall⟩ := eventually_nhds_iff_ball.mp hN
  let b := a + (r / 2 : ℝ)
  have hb : 1 < b.re := by dsimp only [b]; rw [Complex.add_re, hA, Complex.ofReal_re]; linarith
  have hbBall : b ∈ ball a r := by
    rw [mem_ball, dist_eq_norm]
    change ‖a + (r / 2 : ℝ) - a‖ < r
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hBN : ∀ᶠ s in 𝓝 b, s ∈ ball a r ∧ 1 < s.re := by
    have h1 : ∀ᶠ s in 𝓝 b, s ∈ ball a r := isOpen_ball.mem_nhds hbBall
    exact h1.and (Complex.continuous_re.continuousAt.eventually_const_lt hb)
  let M (s : ℂ) := L (P s) - if i = j then 1 else 0
  have hLocal (s : ℂ) (hs : s ∈ ball a r ∧ 1 < s.re) :
      M s = scatteringMatrix Γ C E s i j ∧ scatteringMatrix Γ C E s i j = β s i := by
    have hn : s ≠ a := by
      intro he
      have h := hs.2
      rw [he, hA] at h
      exact (lt_irrefl (1 : ℝ)) h
    obtain ⟨hg, hAe⟩ := hBall s hs.1 hn
    let w := originalIncomingCuspWave Γ C j s T
    let v := ∑ l, β s l • originalIncomingCuspWave Γ C l (1 - s) T
    let u := E j s - w - v
    have hEcont : Continuous (E j s) :=
      continuous_of_zeroExtendedLift_continuousOn Γ
        (initial_eisenstein_zeroExtendedLift_continuousOn Γ C E hE j s hs.2)
    have hWcont : Continuous w := continuous_of_zeroExtendedLift_continuousOn Γ
      (original_incoming_cusp_wave_smooth Γ C j s (hT j)).continuousOn
    have hVcont : Continuous v := by
      rw [show v = fun p => ∑ l, (β s l • originalIncomingCuspWave Γ C l (1 - s) T) p by
        funext p; exact Finset.sum_apply p _ _]
      exact continuous_finsetSum _ fun l _ =>
        (continuous_of_zeroExtendedLift_continuousOn Γ
          (original_incoming_cusp_wave_smooth Γ C l (1 - s) (hT l)).continuousOn).const_smul (β s l)
    have hu : Continuous u := (hEcont.sub hWcont).sub hVcont
    have hrL : MemLp ((P s).1 : Q → ℂ) 2 μ := Lp.memLp _
    have huL : MemLp u 2 μ := (memLp_congr_ae hAe).mp hrL
    have hEqL : huL.toLp u = (P s).1 := Lp.ext (huL.coeFn_toLp.trans hAe.symm)
    have hDeep' : 1 / (2 * Real.sinh (1 / 4)) < (Y⁻¹)⁻¹ := by simpa only [inv_inv] using hDeep
    have hz : HasZeroTailMeans C Y⁻¹ u :=
      (mem_original_zero_mean_atlas_subspace_iff Γ C hArea Y⁻¹ hDeep' u huL).1 (by
        simpa only [inv_inv, hEqL] using hPzero s)
    have hU (p : Q) : E j s p = u p + w p + ∑ l,
        β s l * originalIncomingCuspWave Γ C l (1 - s) T p := by
      simp only [u, v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      abel
    refine ⟨?_, original_initial_scattering_eq_outgoing_of_zero_means Γ C hE i j s hs.2
      hT hYT hY (β s) u hu hz hU⟩
    have hMean := hEval (P s) hg u hu hAe.symm
    have hSame : (∫ t in Icc (0 : ℝ) 1, u (Cusps.horocyclePoint Γ (C.scaling i) t y₁)) =
        ∫ t in Icc (0 : ℝ) 1, E j s (Cusps.horocyclePoint Γ (C.scaling i) t y₁) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only [y₁]
      have hFirst := hCut j s t ht
      have hOther (l : Fin C.count) := hCut l (1 - s) t ht
      simp only [u, w, v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hFirst, hOther, mul_zero, Finset.sum_const_zero, sub_zero]
    exact congrArg (fun z : ℂ => z - if i = j then 1 else 0) (hMean.trans hSame)
  have hIn := hBN.mono hLocal
  refine ⟨L, hEval, r, hr, fun s hs hR => (hLocal s ⟨hs, hR⟩).2, ?_⟩
  let D (s : ℂ) := M s - β s i
  have hD : MeromorphicOn D univ := fun s _ =>
    ((meromorphicAt_linear_test L (hP s)).fun_sub analyticAt_const.meromorphicAt).fun_sub (hβ s)
  have hTop : meromorphicOrderAt D b = ⊤ := meromorphicOrderAt_eq_top_iff.mpr <|
    (hIn.filter_mono nhdsWithin_le_nhds).mono fun s hs => sub_eq_zero.mpr (hs.1.trans hs.2)
  intro s₀
  exact (meromorphicOrderAt_eq_top_iff.mp
    (hD.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
      (mem_univ b) (mem_univ s₀) hTop)).mono fun s hs => sub_eq_zero.mp hs

#print axioms exists_original_scattering_average_germ

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
