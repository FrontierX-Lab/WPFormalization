import Papers.WP.Proof.Local.FullWindowProjective.PrimitiveDecoder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
open scoped Classical
namespace WP.V5.Local.PrimitiveRecovery
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.WindowGroup WP.V5.Local.WindowSupport WP.V5.Local.BallBorel

/-- Ambient primitivity is recovered from the SAME full window: any proper
root of an atom has no larger displacement and hence belongs to the generated
subgroup. The two groups need not be equal globally. -/
theorem primitive_generated_full_window (Γ : SurfaceGroup) (N : ℕ) (R : ℝ) (hRN : R≤(N : ℝ)) :
    primitiveConfigurationExact
      (generatedSurface ⟨actualFullWindow Γ N,actual_full_window_validGenerated Γ N⟩) R=
      primitiveConfigurationExact Γ R := by
  let q := actualFullWindow Γ N
  let hq := actual_full_window_validGenerated Γ N
  have hle : generatedGroup q ≤ Γ.val.group := generated_full_window_le Γ N
  have he : (primitiveConfigurationExact (generatedSurface ⟨q,hq⟩) R).atoms=
      (primitiveConfigurationExact Γ R).atoms := by
    apply Finset.ext
    intro a
    rw [mem_primitiveConfigurationExact,mem_primitiveConfigurationExact]
    change (IsPrimitiveIn (generatedGroup q) a ∧ displacement a ≤ R) ↔
      (IsPrimitiveIn Γ.val.group a ∧ displacement a ≤ R)
    constructor
    · rintro ⟨ha,hd⟩
      refine ⟨⟨hle ha.1,ha.2.1,?_⟩,hd⟩
      intro b hb m hm hpow
      have hdb : displacement b ≤ displacement a := by
        have h := point_displacement_le_positive_power Γ.val.group Γ.property.2 b hb m
          (by omega) UpperHalfPlane.I
        change displacement b ≤ displacement (b^m) at h
        rwa [hpow] at h
      have hbq : b∈q.atoms := (mem_actualFullWindow Γ N b).mpr ⟨hb,(hdb.trans hd).trans hRN⟩
      exact ha.2.2 b (Subgroup.subset_closure hbq) m hm hpow
    · rintro ⟨ha,hd⟩
      refine ⟨⟨Subgroup.subset_closure ((mem_actualFullWindow Γ N a).mpr ⟨ha.1,hd.trans hRN⟩),ha.2.1,?_⟩,hd⟩
      intro b hb m hm hpow
      exact ha.2.2 b (hle hb) m hm hpow
  exact congrArg Configuration.mk he

/-- Explicit empty configuration outside the good generated-group locus;
only true source windows are used in the recovery and law identities. -/
def fullPrimitiveDecoder (R : ℝ) (q : Configuration PSL2) : Configuration PSL2 :=
  if h : ValidGenerated q then primitiveConfigurationExact (generatedSurface ⟨q,h⟩) R
  else emptyConfiguration

theorem measurable_fullPrimitiveDecoder (R : ℝ) : Measurable (fullPrimitiveDecoder R) := by
  let := WP.V5.Local.BallBorel.ClassicalTopology.secondCountableSubgroupState
  have hg : Measurable (fun q : GoodConfiguration =>
      primitiveConfigurationExact (generatedSurface q) R) :=
    (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact R).comp
      measurable_generatedSurface
  exact hg.dite measurable_const measurableSet_goodConfiguration

theorem fullPrimitiveDecoder_recovers_actual (Γ : SurfaceGroup) (N : ℕ)
    (R : ℝ) (hRN : R≤(N : ℝ)) :
    fullPrimitiveDecoder R (actualFullWindow Γ N)=primitiveConfigurationExact Γ R := by
  rw [fullPrimitiveDecoder,dite_eq_left (actual_full_window_validGenerated Γ N)]
  exact primitive_generated_full_window Γ N R hRN
end WP.V5.Local.PrimitiveRecovery
