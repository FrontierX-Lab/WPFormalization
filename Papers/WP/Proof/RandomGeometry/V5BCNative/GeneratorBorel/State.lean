import Papers.WP.Proof.RandomGeometry.V5BCNative.GeneratorBorel.Words
import Mathlib.SetTheory.Cardinal.Free

/-! True hit-open/miss-compact Chabauty Borel on actual closed PSL subgroups.
The old Cornulier second-countability leaf is reused only in the final
actual-space corollary; no new classic or wanted decoding law is added. -/
noncomputable section
open Set MeasureTheory Topology TopologicalSpace
namespace WP.V5.Brownian.BC.GeneratorBorel
open WP.V5.Local WP.V5.Local.Representation

lemma measurable_preimage_table_hit (U : Set PSL2) (hU : MeasurableSet U) :
    MeasurableSet (tableState ⁻¹' hit U) := by
  have he : tableState ⁻¹' hit U=⋃ w : FreeGroup ℕ,{q : ClosedGeneratorTable | FreeGroup.lift q.val w∈U} := by
    ext q
    simp only [Set.mem_preimage,table_hit_iff,Set.mem_iUnion,Set.mem_ofPred_eq]
  rw [he]
  apply MeasurableSet.iUnion
  intro w
  exact ((measurable_word w).comp measurable_subtype_coe) hU

lemma measurable_preimage_table_miss (K : Set PSL2) (hK : MeasurableSet K) :
    MeasurableSet (tableState ⁻¹' miss K) := by
  have he : tableState ⁻¹' miss K=(tableState ⁻¹' hit K)ᶜ := by
    ext q
    simp only [Set.mem_preimage,miss,hit,Set.mem_ofPred_eq,Set.mem_compl_iff,
      Set.disjoint_iff_inter_eq_empty,Set.not_nonempty_iff_eq_empty]
  rw [he]
  exact (measurable_preimage_table_hit K hK).compl

lemma measurable_tableState_of_secondCountable [SecondCountableTopology SubgroupState] :
    Measurable tableState := by
  have hb : (inferInstance : MeasurableSpace SubgroupState)=
      MeasurableSpace.generateFrom chabautySubbasis := borel_eq_generateFrom_of_subbasis rfl
  have hm : @Measurable ClosedGeneratorTable SubgroupState inferInstance
      (MeasurableSpace.generateFrom chabautySubbasis) tableState := by
    apply measurable_generateFrom
    rintro S (⟨U,hU,rfl⟩ | ⟨K,hK,rfl⟩)
    · exact measurable_preimage_table_hit U hU.measurableSet
    · exact measurable_preimage_table_miss K hK.isClosed.measurableSet
  exact Eq.mp (congrArg (fun m : MeasurableSpace SubgroupState =>
    @Measurable ClosedGeneratorTable SubgroupState inferInstance m tableState) hb.symm) hm

lemma measurable_tableState : Measurable tableState := by
  let := WP.V5.Local.BallBorel.ClassicalTopology.secondCountableSubgroupState
  exact measurable_tableState_of_secondCountable

lemma measurable_tableState_family {A : Type*} [MeasurableSpace A]
    (g : A → ℕ → PSL2) (hg : ∀ i,Measurable (fun a => g a i))
    (hc : ∀ a,IsClosed (Subgroup.closure (Set.range (g a)) : Set PSL2)) :
    Measurable (fun a => tableState ⟨g a,hc a⟩) := by
  apply measurable_tableState.comp
  exact (measurable_pi_iff.mpr hg).subtype_mk

end WP.V5.Brownian.BC.GeneratorBorel
