import Papers.WP.Proof.HigherOrder.V5SourceJointTiltComparison
import Papers.WP.Proof.HigherOrder.V5GivenSourcePoissonCoefficient
import Papers.WP.Proof.HigherOrder.V5GivenSourceOriginCircle
import Papers.WP.Proof.HigherOrder.V5SourceOriginCoefficientComparison

set_option maxHeartbeats 2200000
noncomputable section
namespace WP.HigherOrder.V5
open Set WP.Analysis WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

/-- The actual FE12 family and ordinary normalized kernel produce one global
source, its true tilt domain, and its real optimal approximation together.
No source-specific error premise is admitted by this producer. -/
lemma actual_joint_source_real_and_domain (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ)
      (Cfe Bfe cFE κ a0 Cr Hr cU : ℝ),
      MarkedGevreyOneFamily P p Ω L Cfe Bfe ∧
      OrdinaryMarkedSourceGerms p Ω U S Bc Yc ∧
      0 < cFE ∧ 0 < κ ∧ κ ≤ cFE ∧ κ*Bfe < 1/2 ∧ 0 < a0 ∧ 1 ≤ Cr ∧ 1 < Hr ∧ 0 < cU ∧
      (∀ h : ℝ, 1 ≤ h → ∀ x ∈ Ioo (0:ℝ) xCritical,
        let M := min h (h*Psi x)
        let σ := Real.sqrt (h*euler Psi x)
        ∀ w : ℂ, ‖w‖ ≤ cU*Real.sqrt M →
          (x:ℂ)*Complex.exp (w/(σ:ℂ)) ∈ U ∧ x*Real.exp (w.re/σ) ∈ Ioo (0:ℝ) xCritical) ∧
      (∀ g : ℕ, Hr ≤ (complexity g p:ℝ) →
        let h : ℝ := complexity g p
        let J := ⌊κ*h⌋₊
        Bfe*((J:ℝ)+1)/h < 1/2 ∧
        (∀ K : ℕ, (K:ℝ) ≤ cFE*h → ∀ Y ∈ Ico (0:ℝ) y₀,
          |Real.pi*markedF P g p (XR Y)/markedModel g p Y-
            ∑ s ∈ Finset.range (K+1), markedCoefficient P p s Y/h^s| ≤
              Cfe*Bfe^(K+1)*((K+1).factorial:ℝ)/h^(K+1)) ∧
        (∀ z ∈ Ω, ‖finiteMarkedFactor L h J z-1‖ ≤ Cr/h) ∧
        AnalyticOnNhd ℂ (sourceFiniteModel g p L S Bc Yc κ) U ∧
        (∀ x ∈ Ico (0:ℝ) xCritical,
          sourceFiniteModel g p L S Bc Yc κ x =
            ((markedModel g p (inverseY x)/Real.pi*realFiniteMarkedFactor P p h J (inverseY x):ℝ):ℂ) ∧
          sourceMarkedFunction P g p x = (markedF P g p x:ℂ) ∧
          sourceFiniteModel g p L S Bc Yc κ x ≠ 0 ∧ sourceMarkedFunction P g p x ≠ 0 ∧
          ‖sourceModelRelativeError P g p L S Bc Yc κ x‖ ≤ Cr*Real.exp (-a0*h)) ∧
        (∀ z ∈ Ω, ‖finiteMarkedFactor L h J z-1‖ ≤ 2*Cfe*Bfe/h ∧
          1/2 ≤ ‖finiteMarkedFactor L h J z‖ ∧ ‖finiteMarkedFactor L h J z‖ ≤ 2 ∧
          finiteMarkedFactor L h J z ≠ 0) ∧
        (∀ Y ∈ Icc (0:ℝ) y₀, finiteMarkedFactor L h J Y = (realFiniteMarkedFactor P p h J Y:ℂ)) ∧
        (∀ Y ∈ Ico (0:ℝ) y₀, |(Real.pi*markedF P g p (XR Y)/markedModel g p Y)/
          realFiniteMarkedFactor P p h J Y-1| ≤ 2*Cfe*Real.exp (-a0*h))) := by
  obtain ⟨Ω,L,Cfe,Bfe,cFE,HFE,hfamily,hcFE,hHFE,hL0,hFE⟩ := actual_marked_source_family P p hp
  obtain ⟨Ωk,hΩk,hk,R,Q,Ah,hR,hQ,hAh,_hkh,hmatch,_hunit,hraw,hR0,hRd⟩ :=
    common_holomorphic_normalized_kernel_data
  obtain ⟨d⟩ := exists_criticalGaussianCoordinateData
  have hΩ := hfamily.1
  have hcover := hfamily.2.1
  obtain ⟨U,cU,_hU,hsource,hcU,hmap⟩ := kernel_source_uniform_tilt_domain P p hp d Ωk Ω R Q Ah
    hΩk hΩ hk hcover hR hQ hAh hraw (fun Y hY => (hmatch Y hY).1)
    (fun Y hY => (hmatch Y hY).2.1) hR0 hRd
  let S := kernelSourcePhase P R Ah
  let Bc := kernelSourceAmplitude P p R Q Ah
  let Yc := PositiveConvolution.planarInverse P
  obtain ⟨κ,a0,Cr,Hr0,hκ,hκFE,hκB,ha0,hCr,hHr0,hreal⟩ :=
    source_real_optimal_comparison_of_marked_family P p hp Ω U L S Bc Yc Cfe Bfe cFE HFE
      hfamily hL0 hcFE hHFE hsource hFE
  let Hr : ℝ := max HFE Hr0
  have hHr : 1 < Hr := hHr0.trans_le (le_max_right _ _)
  refine ⟨Ω,U,L,S,Bc,Yc,Cfe,Bfe,cFE,κ,a0,Cr,Hr,cU,hfamily,hsource,hcFE,hκ,hκFE,hκB,
    ha0,hCr,hHr,hcU,hmap,?_⟩
  intro g hg
  have he := hreal g ((le_max_right _ _).trans hg)
  have hHrFE : HFE ≤ (complexity g p:ℝ) := (le_max_left _ _).trans hg
  exact ⟨he.1,fun K hK Y hY => hFE g K hHrFE hK Y hY,he.2.1,he.2.2.1,he.2.2.2.1,
    he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2⟩

end WP.HigherOrder.V5
