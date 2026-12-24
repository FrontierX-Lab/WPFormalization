import Papers.WP.Proof.Local.FullWindowLaws.Restriction
import Papers.WP.Proof.Local.BallBorel.GeneratedSurface
import Papers.WP.Proof.Local.BallBorel.ClassicalTopology

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Topology MeasureTheory
open scoped Classical
namespace WP.V5.Local.WindowSupport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.WindowGroup
open WP.V5.Local.WindowLaw WP.V5.Local.BallBorel

abbrev MatrixBasis := TopologicalSpace.countableBasis PSL2

theorem basis_open (U : MatrixBasis) : IsOpen U.val :=
  TopologicalSpace.isOpen_of_mem_countableBasis U.property

theorem atom_mem_iff_basis_hits (q : Configuration PSL2) (a : PSL2) :
    a ∈ q.atoms ↔ ∀ U : MatrixBasis, a ∈ U.val → ((q.atoms : Set PSL2) ∩ U.val).Nonempty := by
  constructor
  · intro ha U hU
    exact ⟨a,ha,hU⟩
  · intro h
    by_contra hn
    have ho : IsOpen (q.atoms : Set PSL2)ᶜ := q.atoms.finite_toSet.isClosed.isOpen_compl
    obtain ⟨U,hU,haU,hUq⟩ :=
      (TopologicalSpace.isBasis_countableBasis PSL2).exists_subset_of_mem_open hn ho
    obtain ⟨b,hbq,hbU⟩ := h ⟨U,hU⟩ haU
    exact hUq hbU hbq

theorem configuration_eq_iff_basis_zero (q r : Configuration PSL2) :
    q=r ↔ ∀ U : MatrixBasis,
      (q.countingMeasure U.val=0 ↔ r.countingMeasure U.val=0) := by
  constructor
  · rintro rfl U
    rfl
  · intro h
    have hi (p t : Configuration PSL2)
        (hpt : ∀ U : MatrixBasis,
          (p.countingMeasure U.val=0 ↔ t.countingMeasure U.val=0)) :
        (p.atoms : Set PSL2) ⊆ t.atoms := by
      intro a ha
      apply (atom_mem_iff_basis_hits t a).mpr
      intro U haU
      have hn : ¬Disjoint (p.atoms : Set PSL2) U.val :=
        fun hd => Set.disjoint_left.mp hd ha haU
      have ht : ¬Disjoint (t.atoms : Set PSL2) U.val := by
        intro hd
        apply hn
        exact (counting_zero_iff_disjoint p U.val (basis_open U).measurableSet).mp
          ((hpt U).mpr ((counting_zero_iff_disjoint t U.val (basis_open U).measurableSet).mpr hd))
      exact Set.not_disjoint_iff_nonempty_inter.mp ht
    have he : q.atoms=r.atoms := Finset.coe_injective (Set.Subset.antisymm
      (hi q r h) (hi r q (fun U => (h U).symm)))
    exact congrArg Configuration.mk he

/-- Actual Borel equality for the original counting-evaluation sigma, without
atom selectors or a StandardBorel assertion for configurations. -/
theorem measurableSet_configuration_eq {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → Configuration PSL2} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {ω | f ω=g ω} := by
  have he : {ω | f ω=g ω} = ⋂ U : MatrixBasis,
      {ω | (f ω).countingMeasure U.val=0 ↔ (g ω).countingMeasure U.val=0} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iInter,configuration_eq_iff_basis_zero]
  rw [he]
  apply MeasurableSet.iInter
  intro U
  have ha := ((Measure.measurable_coe (basis_open U).measurableSet).comp
    (ExpectedProof.measurable_countingMeasure.comp hf)) (measurableSet_singleton 0)
  have hb := ((Measure.measurable_coe (basis_open U).measurableSet).comp
    (ExpectedProof.measurable_countingMeasure.comp hg)) (measurableSet_singleton 0)
  convert (ha.inter hb).union (ha.compl.inter hb.compl) using 1
  ext ω
  simp only [mem_union,mem_inter_iff,mem_compl_iff,mem_preimage,
    mem_singleton_iff,Function.comp_apply,mem_ofPred_eq]
  tauto

end WP.V5.Local.WindowSupport
