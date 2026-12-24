import Papers.WP.Proof.Local.FullWindowProjective.ProductSupport
import Papers.WP.Proof.Local.BallBorel.DisplacementRoots
import Papers.WP.Proof.Local.SamplingFamily.PrimitiveConfiguration

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
open scoped Classical
namespace WP.V5.Local.WindowProjective
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.WindowGroup
open WP.V5.Local.WindowLaw WP.V5.Local.WindowSupport WP.V5.Local.BallBorel
open WP.V5.Local.TupleIntegral

def primitiveFullDecoder (N : ℕ) (q : Configuration PSL2) : Configuration PSL2 :=
  if h : ValidGenerated q then actualFullWindow (generatedSurface ⟨q,h⟩) N else emptyConfiguration

theorem primitiveFullDecoder_good (N : ℕ) (q : GoodConfiguration) :
    primitiveFullDecoder N q.val=actualFullWindow (generatedSurface q) N := by
  simp only [primitiveFullDecoder,dite_eq_left q.property]

theorem measurable_primitiveFullDecoder (N : ℕ) : Measurable (primitiveFullDecoder N) := by
  let := WP.V5.Local.BallBorel.ClassicalTopology.secondCountableSubgroupState
  have hg : Measurable (fun q : GoodConfiguration => actualFullWindow (generatedSurface q) N) :=
    (measurable_actual_full_window N).comp measurable_generatedSurface
  exact hg.dite measurable_const measurableSet_goodConfiguration

/-- Primitive roots recover the SAME actual full window, including identity
and every power. This does not identify the generated group globally with Γ. -/
theorem primitive_decoder_recovers_actual_window (Γ : SurfaceGroup) (N : ℕ) :
    primitiveFullDecoder N (primitiveConfigurationExact Γ (N : ℝ))=actualFullWindow Γ N := by
  let q := primitiveConfigurationExact Γ (N : ℝ)
  have hq : ValidGenerated q := primitiveConfiguration_valid Γ (N : ℝ)
    (finite_primitiveWindow Γ.val.group (N : ℝ))
  rw [primitiveFullDecoder,dite_eq_left hq]
  have hle : generatedGroup q ≤ Γ.val.group :=
    generated_primitive_le Γ (N : ℝ) (finite_primitiveWindow Γ.val.group (N : ℝ))
  have he : (actualFullWindow (generatedSurface ⟨q,hq⟩) N).atoms=(actualFullWindow Γ N).atoms := by
    apply Finset.ext
    intro a
    rw [mem_actualFullWindow,mem_actualFullWindow]
    change a ∈ generatedGroup q ∧ displacement a ≤ (N : ℝ) ↔
      a ∈ Γ.val.group ∧ displacement a ≤ (N : ℝ)
    refine ⟨fun ha => ⟨hle ha.1,ha.2⟩,?_⟩
    rintro ⟨ha,hd⟩
    refine ⟨?_,hd⟩
    by_cases hn : a=1
    · rw [hn]
      exact Subgroup.one_mem _
    · obtain ⟨b,hb,m,_hm,hpow,hdb⟩ :=
        exists_primitive_power_with_displacement Γ.val.group Γ.property.2 a ha hn
      have hbd : displacement b ≤ displacement a := hdb UpperHalfPlane.I
      have hbq : b ∈ q.atoms := (mem_primitiveConfigurationExact Γ (N : ℝ) b).mpr
        ⟨hb,hbd.trans hd⟩
      rw [←hpow]
      exact Subgroup.pow_mem _ (Subgroup.subset_closure hbq) m
  exact congrArg Configuration.mk he

theorem primitive_decoder_realizable (N : ℕ) (q : GoodConfiguration) :
    RealizableAt N (primitiveFullDecoder N q.val) := by
  rw [primitiveFullDecoder_good]
  exact actual_full_window_realizable (generatedSurface q) N

end WP.V5.Local.WindowProjective
