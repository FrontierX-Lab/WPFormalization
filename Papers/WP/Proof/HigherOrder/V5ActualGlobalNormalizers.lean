import Papers.WP.Proof.HigherOrder.V5GlobalVarianceNormalizer

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- Ordinary actual kernel units and the principal variance branch.  Every
field is produced below; no Gevrey, coefficient or remainder bound is data. -/
structure ActualGaussianUnits (d : ℝ) where
  kernel : CriticalKernelUnits
  domain : Set ℂ
  L : ℂ → ℂ
  domain_open : IsOpen domain
  domain_convex : Convex ℝ domain
  domain_cover : ∀ δ ∈ Icc (0:ℝ) d, (δ:ℂ) ∈ domain
  A_analytic : AnalyticOnNhd ℂ kernel.A domain
  a_analytic : AnalyticOnNhd ℂ kernel.a₁ domain
  r_analytic : AnalyticOnNhd ℂ kernel.r₁ domain
  psi_analytic : AnalyticOnNhd ℂ kernel.psiUnit domain
  variance_analytic : AnalyticOnNhd ℂ kernel.varianceUnit domain
  positive : ∀ z ∈ domain, 0 < (kernel.A z).re ∧ 0 < (kernel.a₁ z).re ∧
    0 < (kernel.r₁ z).re ∧ 0 < (kernel.psiUnit z).re ∧ 0 < (kernel.varianceUnit z).re
  physical : ∀ δ ∈ Ioo (0:ℝ) y₀,
    kernel.A (δ:ℂ)=(WP.A (y₀-δ):ℂ) ∧
    (WP.a (y₀-δ):ℂ)=(δ:ℂ)*kernel.a₁ (δ:ℂ) ∧
    (WP.r (y₀-δ):ℂ)=(δ:ℂ)*kernel.r₁ (δ:ℂ)
  L_analytic : AnalyticOnNhd ℂ L domain
  L_zero : L 0=(((Real.sqrt (5*y₀^2))⁻¹:ℝ):ℂ)
  L_ne_zero : ∀ z ∈ domain, L z ≠ 0
  normalization : ∀ δ ∈ Ioo (0:ℝ) y₀, (δ:ℂ) ∈ domain →
    (δ:ℂ)^2*L (δ:ℂ)=((Real.sqrt (euler Psi (XR (y₀-δ))))⁻¹:ℝ) ∧
    kernel.psiUnit (δ:ℂ)*L (δ:ℂ)=
      ((Psi (XR (y₀-δ))/Real.sqrt (euler Psi (XR (y₀-δ))):ℝ):ℂ)

lemma exists_actual_gaussian_units (d : ℝ) (hd : d ∈ Ico (0:ℝ) y₀) :
    Nonempty (ActualGaussianUnits d) := by
  obtain ⟨D,hD,_hDconv,hcoverD,k,hA,ha,hr,hphys,hpos⟩ := actual_global_critical_kernel_units
  obtain ⟨V,hV,hconv,hcoverV,hVD,hp,hv,hpositive⟩ :=
    global_units_positive_neighborhood k D hD hcoverD hA ha hr hphys hpos d hd
  have h0V : (0:ℂ) ∈ V := by simpa only [Complex.ofReal_zero] using hcoverV 0 ⟨le_rfl,hd.1⟩
  obtain ⟨L,hL,hL0,hLn,hLtrace⟩ := global_variance_normalizer k V h0V hv
    (fun z hz => (hpositive z hz).2.2.2.2) hphys hp
  exact ⟨{
    kernel := k
    domain := V
    L := L
    domain_open := hV
    domain_convex := hconv
    domain_cover := hcoverV
    A_analytic := hA.mono hVD
    a_analytic := ha.mono hVD
    r_analytic := hr.mono hVD
    psi_analytic := hp
    variance_analytic := hv
    positive := hpositive
    physical := hphys
    L_analytic := hL
    L_zero := hL0
    L_ne_zero := hLn
    normalization := hLtrace }⟩

end WP.HigherOrder.V5
