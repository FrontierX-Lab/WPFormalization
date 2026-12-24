import Papers.WP.Proof.Local.FactorialGroup.FactorialCauchy
import Papers.WP.Proof.Local.TupleIntegral.PolishAndCap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
open scoped UpperHalfPlane
namespace WP.V5.Local.FactorialGroup
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.BallBorel WP.V5.Local.UniformPrimitiveProof

/-- The common finite cap works at every real cutoff before the subgroup or
any of its probability laws is chosen. -/
theorem exists_common_actual_primitive_cap_real (R : ℝ) :
    ∃ M : ℕ, ∀ Γ : SurfaceGroup, (primitiveConfigurationExact Γ R).atoms.card ≤ M := by
  obtain ⟨M,hM⟩ := uniform_primitiveWindow_bound R
  refine ⟨M,fun Γ => ?_⟩
  let : DiscreteTopology Γ.val.group := Γ.property.1
  let : IsCancelSMul Γ.val.group ℍ := free_psl_of_discrete_torsionFree Γ.val.group Γ.property.2
  change (finite_primitiveWindow Γ.val.group R).toFinset.card ≤ M
  rw [← Set.ncard_eq_toFinset_card _ (finite_primitiveWindow Γ.val.group R)]
  exact (hM Γ.val.group).2

theorem actual_primitive_law_cap_real (ρ : Measure SurfaceGroup) (R : ℝ) (M : ℕ)
    (hM : ∀ Γ : SurfaceGroup, (primitiveConfigurationExact Γ R).atoms.card ≤ M) :
    ∀ᵐ q ∂ρ.map (fun Γ => primitiveConfigurationExact Γ R), q.atoms.card ≤ M := by
  apply (ae_map_iff (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact R).aemeasurable
    (measurableSet_configuration_cap M)).mpr
  exact ae_of_all _ hM

theorem exists_common_actual_primitive_cap (N : ℕ) :
    ∃ M : ℕ, ∀ Γ : SurfaceGroup, (primitiveConfigurationExact Γ (N : ℝ)).atoms.card ≤ M :=
  exists_common_actual_primitive_cap_real (N : ℝ)

theorem actual_primitive_law_cap (ρ : Measure SurfaceGroup) (N M : ℕ)
    (hM : ∀ Γ : SurfaceGroup, (primitiveConfigurationExact Γ (N : ℝ)).atoms.card ≤ M) :
    ∀ᵐ q ∂ρ.map (fun Γ => primitiveConfigurationExact Γ (N : ℝ)), q.atoms.card ≤ M :=
  actual_primitive_law_cap_real ρ (N : ℝ) M hM

/-- The zero radius is discharged internally, so the actual statistical
factorial premises below need only positive windows/orders, as in the paper. -/
theorem primitive_configuration_zero (Γ : SurfaceGroup) :
    primitiveConfigurationExact Γ 0=emptyConfiguration := by
  let : IsCancelSMul Γ.val.group ℍ := free_psl_of_discrete_torsionFree Γ.val.group Γ.property.2
  have he : (primitiveConfigurationExact Γ 0).atoms=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨⟨ha,hne,_⟩,hd⟩ := (mem_primitiveConfigurationExact Γ 0 a).mp ha
    change displacement a ≤ 0 at hd
    have hz : dist UpperHalfPlane.I (a • UpperHalfPlane.I)=0 := le_antisymm hd dist_nonneg
    have haone : (⟨a,ha⟩ : Γ.val.group)=1 := by
      apply IsCancelSMul.right_cancel _ _ UpperHalfPlane.I
      rw [one_smul]
      change a • UpperHalfPlane.I=UpperHalfPlane.I
      exact (dist_eq_zero.mp hz).symm
    exact hne (congrArg Subtype.val haone)
  exact congrArg Configuration.mk he

theorem primitive_law_zero (ρ : Measure SurfaceGroup) [IsProbabilityMeasure ρ] :
    ρ.map (fun Γ => primitiveConfigurationExact Γ 0)=Measure.dirac emptyConfiguration := by
  have he : (fun Γ : SurfaceGroup => primitiveConfigurationExact Γ 0)=fun _ => emptyConfiguration :=
    funext primitive_configuration_zero
  rw [he,Measure.map_const,measure_univ,one_smul]
end WP.V5.Local.FactorialGroup
