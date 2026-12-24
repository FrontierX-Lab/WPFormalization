import Papers.WP.Proof.Spectral.Huang.Nonsimple.FibreBasics
import Papers.WP.Proof.External.Classical.HuangActualBorderedIntrinsicFibre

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

theorem actual_edge_fibre_envelope
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered) :
    ∃K:ℝ,1 ≤ K ∧ ∀(h a k:ℕ)(hs:WP.Stable h (a+k)),1 ≤ k → ∀p:CarrierPattern k,
      ∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →
      Measurable (edgeFibre A h a k hs p f T) ∧
      (∀y:p.Edge→ℝ,|edgeFibre A h a k hs p f T y| ≤
        K*(carrierComplexity h a k:ℝ)*(1+T)*Real.exp T*B) ∧
      ∀y:p.Edge→ℝ,y∉edgeSupport p T → edgeFibre A h a k hs p f T y=0 := by
  obtain ⟨K,hK,hclassic⟩ := Classical.actual_normal_bordered_intrinsic_fibre G H A Bsrc Wsrc Dsrc
  refine ⟨K,hK,?_⟩
  intro h a k hs hk p f T B hf
  refine ⟨edge_fibre_measurable A h a k hs p f T B hf,?_,?_⟩
  · intro y
    by_cases hy : ∀e,0<y e
    · exact (hclassic h a k hs hk (p.slotLengths y) (p.slotLengths_positive y hy) f T B hf).1
    · rw [edge_fibre_zero_nonpositive A h a k hs p f T y hy,abs_zero]
      have hK0 : 0 ≤ K := by linarith
      have hT : 0 ≤ T := hf.1
      have hB : 0 ≤ B := hf.2.1
      positivity
  · intro y hy
    by_cases hp : ∀e,0<y e
    · have hlen : 2*T<∑i,p.slotLengths y i := by
        by_contra hnot
        exact hy ⟨hp,le_of_not_gt hnot⟩
      exact (hclassic h a k hs hk (p.slotLengths y) (p.slotLengths_positive y hp) f T B hf).2.1 hlen
    · exact edge_fibre_zero_nonpositive A h a k hs p f T y hp

end WP.V5.Spectral.NormalBorderedRetained
