import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ActualScatteringReflectionGerms
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalGraphForceOrthogonality
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalGraphOrthogonalPole
import Papers.WP.Proof.Spectral.ActualLaplacian.NativeClosedLaplacianFacts

/-! The actual critical-line graph germ has no pole. The scattering
coefficients and the zero-tail closed-graph response extend together. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open Filter Set MeasureTheory Matrix
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal InnerProductSpace BigOperators ComplexConjugate
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.DenseCuspZero WP.V5.Stage1.RegularizedHeat.SourceProposal
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ
local notation "M" => Matrix (Fin C.count) (Fin C.count) ℂ

set_option maxHeartbeats 5500000 in
-- The graph and its forcing are tied to the same finite family of analytic cusp coefficients.
/-- The meromorphic graph and every outgoing coefficient are regular at all
original critical parameters, including the exact threshold. -/
theorem actual_critical_graph_analytic_germ
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ ≠ ⊤)
    {T Y : ℝ} (hT : ∀ i, C.height i < T) (hYT : T + 1 ≤ Y)
    (hY : 0 < Y) (hDeep : 1 / (2 * Real.sinh (1 / 4)) < Y)
    (F : Fin C.count → ℂ → V)
    (hF : ∀ i z, AnalyticAt ℂ (F i) z ∧
      (F i z : Q → ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i z T)
    (B : ℂ → M) (hB : ∀ i j, Meromorphic (fun s => B s i j))
    (P : ℂ → Fin C.count → V × V) (hP : ∀ j, Meromorphic (fun s => P s j))
    (hGraph : ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, ∀ j, P s j ∈ (laplacian Γ hG).graph)
    (hZero : ∀ s j, (P s j).1 ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep)
    (hForce : ∀ s j, (P s j).2 = (s * (1 - s)) • (P s j).1 - F j s -
      ∑ i, B s i j • F i (1 - s))
    (s₀ : ℂ) (hs₀ : s₀.re = 1 / 2) (j : Fin C.count) :
    ∃ (G : ℂ → V × V) (b : Fin C.count → ℂ → ℂ),
      AnalyticAt ℂ G s₀ ∧ (∀ i, AnalyticAt ℂ (b i) s₀) ∧
      G s₀ ∈ (laplacian Γ hG).graph ∧
      (fun s => P s j) =ᶠ[𝓝[≠] s₀] G ∧
      ∀ i, (fun s => B s i j) =ᶠ[𝓝[≠] s₀] b i := by
  classical
  have hData (i : Fin C.count) := actual_scattering_critical_coefficients_have_analytic_germs Γ C
    hG hArea hT hYT hY hDeep F (fun k z => (hF k z).2) B hB P hGraph hZero hForce s₀ hs₀ i j
  choose b hb hbEq using hData
  let A := laplacian Γ hG
  let K := originalZeroMeanAtlasSubspace Γ C hArea Y hDeep
  let f (s : ℂ) := F j s + ∑ i, b i s • F i (1 - s)
  have hfa : AnalyticAt ℂ f s₀ := (hF j s₀).1.add
    (Finset.analyticAt_fun_sum Finset.univ fun i _ => (hb i).smul
      ((hF i (1 - s₀)).1.comp (analyticAt_const.sub analyticAt_id)))
  have hA : IsClosed (A.graph : Set (V × V)) := actual_laplacian_closed Γ hG
  have hK := original_zero_mean_atlas_subspace_isClosed Γ C hArea Y hDeep
  have hSym (x y : V × V) (hx : x ∈ A.graph) (hy : y ∈ A.graph) :
      ⟪x.1,y.2⟫_ℂ = ⟪x.2,y.1⟫_ℂ := by
    obtain ⟨u,hu,hu'⟩ := A.mem_graph_iff.mp hx
    obtain ⟨v,hv,hv'⟩ := A.mem_graph_iff.mp hy
    have h := actual_laplacian_formal_symmetry Γ hG u v
    change ⟪A u,(v : V)⟫_ℂ = ⟪(u : V),A v⟫_ℂ at h
    simpa only [hu, hu', hv, hv'] using h.symm
  have hReal : conj (s₀ * (1 - s₀)) = s₀ * (1 - s₀) := by
    have he : (s₀ * (1 - s₀)).im = 0 := by
      simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, zero_sub, hs₀]
      ring
    apply Complex.ext
    · exact Complex.conj_re _
    · simp only [Complex.conj_im, he, neg_zero]
  have hSame : ∀ᶠ s in 𝓝[≠] s₀, (P s j).2 = (s * (1 - s)) • (P s j).1 - f s := by
    filter_upwards [eventually_all.mpr hbEq] with s hs
    have he : (∑ i, B s i j • F i (1 - s)) = ∑ i, b i s • F i (1 - s) :=
      Finset.sum_congr rfl fun i _ => by rw [hs i]
    rw [hForce, he]
    dsimp only [f]
    rw [sub_add_eq_sub_sub]
  have hOrthog (u : V) (hu : u ∈ K) (hEig : (u, (s₀ * (1 - s₀)) • u) ∈ A.graph) :
      ∀ᶠ s in 𝓝[≠] s₀, ⟪u,f s⟫_ℂ = 0 := by
    filter_upwards with s
    have hPair (i : Fin C.count) (z : ℂ) :=
      actual_critical_zero_mean_eigenvector_pairs_zero Γ C hG hArea s₀ hs₀ hY hDeep u hu hEig
        i z (hT i) (F i z) (hF i z).2
    simp only [f, inner_add_right, inner_sum, inner_smul_right, hPair, mul_zero,
      Finset.sum_const_zero, add_zero]
  obtain ⟨G,hGa,hGEq⟩ := original_meromorphic_graph_analytic_of_orthogonal_force A.graph hA
    hSym K hK s₀ hReal (fun z => P z j) (hP j s₀) f hfa
    ((hGraph s₀).mono fun s hs => hs j) (Eventually.of_forall fun z => hZero z j) hSame hOrthog
  have hGGraph : G s₀ ∈ A.graph := by
    apply hA.mem_of_tendsto (b := 𝓝[≠] s₀) hGa.continuousAt.continuousWithinAt
    filter_upwards [hGraph s₀,hGEq] with s hG' he
    rw [← he]
    exact hG' j
  exact ⟨G,b,hGa,hb,hGGraph,hGEq,hbEq⟩

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
