import Papers.WP.Proof.Local.BoundaryPerimeter.Comparison
import Papers.WP.Proof.Local.FGIntrinsicFiber.Actual

/-! The genuine existing FG bound now works with ANY complete catalogue on
the SAME Gamma. Its original existential witness is compared by the proved
physical-component/primitive-period matching, never assumed equal. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.BoundaryPerimeter
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.SupportConjugation WP.V5.Local.CarrierIntegrability
open WP.V5.Local.FGIntrinsicFiber WP.V5.Stage1

local instance (Gamma : SurfaceGroup) : IsCancelSMul Gamma.val.group ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2

/-- One M_R precedes ALL actual FG/noncyclic groups, coherent lifts, complete
boundary catalogues, tuple orders and bounded Borel tests. This is the original
native signed integral and original area/perimeter estimate; no WP instance,
calibration result, length equality, own bound or integrability is a premise. -/
theorem uniform_fg_bound_any_catalogue (R : ℝ) (hR : 0≤R) :
    ∃ M : ℕ, ∀ (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
      (hfg : Gamma.val.group.FG) (hnc : ¬IsCyclic Gamma.val.group)
      (m : ℕ) (C : BoundarySystem Gamma m)
      (j : ℕ) (f : (Fin j→PSL2)→ℝ), Measurable f →
      ∀ K : ℝ, (∀ a, |f a|≤K) →
      |∫ fr, signedQuotientTupleSum Gamma R j
        (relativeCoreSubset (FGCore.coreSurface Gamma.val.group l hfg hnc) Gamma j)
        (relativeCoreSubset_invariant (FGCore.coreSurface Gamma.val.group l hfg hnc)
          (finitely_generated_core_regularity Gamma l hfg hnc)
          (finitely_generated_core_domain_source Gamma l hfg hnc) Gamma
          (finitely_generated_core_sourceDeck Gamma l hfg hnc) j) f fr ∂frameMeasure Gamma|≤
        (M : ℝ)^j*K*(((FGCore.coreSurface Gamma.val.group l hfg hnc).area univ).toReal+
          (∑ i : Fin m, C.lengths i)*Real.sinh (R/2)) := by
  obtain ⟨M,hM⟩ := uniform_finitely_generated_real_intrinsic_fiber_bound R hR
  refine ⟨M,?_⟩
  intro Gamma l hfg hnc m C j f hf K hK
  obtain ⟨k,B,hB⟩ := hM Gamma l hfg hnc
  have hb := hB j f hf K hK
  rw [sum_lengths_eq_of_finitely_generated Gamma l hfg hnc B C] at hb
  exact hb
end WP.V5.BoundaryPerimeter
