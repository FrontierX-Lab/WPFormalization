import Papers.WP.Proof.Spectral.Huang.Nonsimple.FibreIntegrable
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.FibreSupport

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.NormalBorderedRetained
open WP WP.External WP.V5.Spectral.RetainedProof Set MeasureTheory Finset Real Filter
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open scoped _root_.Topology

variable {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} (A:HuangCarrierGeometry G H)

theorem actual_weighted_fibre_integrable
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered) :
    ∃K:ℝ,1 ≤ K ∧ ∀(h a k:ℕ)(hs:WP.Stable h (a+k)),1 ≤ k → ∀p:CarrierPattern k,
      ∀(f:ℝ→ℝ)(T B M:ℝ),HuangTest f T B → 0 ≤ M →
      ∀q:(p.Edge→ℝ)→ℝ,Measurable q → (∀y,y∈edgeSupport p T → |q y| ≤ M) →
      Integrable (fun y=>edgeFibre A h a k hs p f T y*q y) volume ∧
      |∫y,edgeFibre A h a k hs p f T y*q y| ≤
        K*(carrierComplexity h a k:ℝ)*(1+T)*Real.exp T*B*M*(2*T)^(Fintype.card p.Edge) := by
  obtain ⟨K,hK,henv⟩ := actual_edge_fibre_envelope A Bsrc Wsrc Dsrc
  refine ⟨K,hK,?_⟩
  intro h a k hs hk p f T B M hf hM q hq hqbound
  obtain ⟨hmeas,hbound,hzero⟩ := henv h a k hs hk p f T B hf
  have hK0 : 0 ≤ K := by linarith
  have hT := hf.1
  have hB := hf.2.1
  apply integrable_bounded_edge_box p T _ hT _ (hmeas.mul hq).aestronglyMeasurable
  · intro y
    simp only [Pi.mul_apply]
    by_cases hy:y∈edgeSupport p T
    · rw [abs_mul]
      exact mul_le_mul (hbound y) (hqbound y hy) (abs_nonneg _) (by positivity)
    · rw [hzero y hy,zero_mul,abs_zero]
      positivity
  · intro y hy
    simp only [Pi.mul_apply]
    rw [hzero y (fun hm=>hy (edgeSupport_subset_box p T hm)),zero_mul]

end WP.V5.Spectral.NormalBorderedRetained
