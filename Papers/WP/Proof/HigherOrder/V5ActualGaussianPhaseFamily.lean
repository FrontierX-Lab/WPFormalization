import Papers.WP.Proof.HigherOrder.V5GaussianPhaseJetPropagation

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- A jointly produced actual normalized fold and phase family on the whole
Gaussian parameter segment. This proves ordinary geometry, without any G1
or extraction-error conclusion being an input. -/
lemma actual_gaussian_phase_family (a : ℝ) (ha : 0 < a) (hay : a < y₀)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hcover : ∀ Y ∈ Icc a y₀, (Y:ℂ) ∈ Ω) :
    ∃ F : ActualGaussianUnits (y₀-a), ∃ V : Set ℂ,
      IsOpen V ∧ Convex ℝ V ∧ (∀ Y ∈ Icc a y₀, (Y:ℂ) ∈ V) ∧
      V ⊆ Ω ∧ V ⊆ F.parameterDomain ∧
      ∃ r : ℝ, 0 < r ∧ ∃ q : ℂ × ℂ → ℂ,
        AnalyticOnNhd ℂ q (V ×ˢ Metric.ball 0 r) ∧
        AnalyticOnNhd ℂ (F.phase q) (V ×ˢ Metric.ball 0 r) ∧
        (∀ Y ∈ V, q (Y,0)=1 ∧ F.phase q (Y,0)=0 ∧
          deriv (fun u : ℂ => F.phase q (Y,u)) 0=0 ∧
          iteratedDeriv 2 (fun u : ℂ => F.phase q (Y,u)) 0=-1) ∧
        (∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r,
          q (Y,u) ≠ 0 ∧ q (Y,u) ∈ Complex.slitPlane ∧
          X ((y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u))=
            X Y*Complex.exp (Complex.I*u*F.inverseVariance Y) ∧
          (y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u) ∈ Ω ∩ F.parameterDomain) := by
  obtain ⟨F,V,hV,hconv,hcoverV,hVΩ,hVF,r,hr,q,hq,haxis,hfold⟩ :=
    actual_normalized_gaussian_fold_chart a ha hay Ω hΩ hcover
  have hcritV := hcoverV y₀ ⟨hay.le,le_rfl⟩
  have hbranch (Y : ℂ) (hY : Y ∈ V) (u : ℂ) (hu : u ∈ Metric.ball (0:ℂ) r) :
      q (Y,u) ∈ Complex.slitPlane ∧ (y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u) ∈ F.parameterDomain :=
    ⟨(hfold Y hY u hu).2.1,(hfold Y hY u hu).2.2.2.2⟩
  have hjet := actual_global_phase_jets F V hV hconv hcritV hVF r hr q hq haxis
    (fun Y hY u hu => (hfold Y hY u hu).2.2.1) hbranch
  exact ⟨F,V,hV,hconv,hcoverV,hVΩ,hVF,r,hr,q,hq,
    F.phase_analytic V hVF r q hq hbranch,(fun Y hY => ⟨haxis Y hY,hjet Y hY⟩),hfold⟩

end WP.HigherOrder.V5
