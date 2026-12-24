import Papers.WP.Proof.Local.UniversalCyclicModels.SurfaceModels
import Papers.WP.Proof.Local.BallBorel.ClassicalTopology

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set MeasureTheory TopologicalSpace
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.AnnularBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.CyclicModels
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

/-- Countable literal powers give Borel Chabauty dependence of an actual
cyclic family; the witnesses making it a SurfaceGroup are never selected
measurably or used as arbitrary coordinate data. -/
theorem measurable_cyclic_surface_family {X : Type*} [MeasurableSpace X]
    (Gamma : X → SurfaceGroup) (a : X → PSL2) (ha : Measurable a)
    (hG : ∀ x, (Gamma x).val.group=Subgroup.zpowers (a x)) : Measurable Gamma := by
  let _ := BallBorel.ClassicalTopology.secondCountableSubgroupState
  have hh (U : Set PSL2) (hU : MeasurableSet U) :
      MeasurableSet ((fun x => (Gamma x).val) ⁻¹' hit U) := by
    have he : ((fun x => (Gamma x).val) ⁻¹' hit U)=⋃ n : ℤ, {x | a x ^ n∈U} := by
      ext x
      simp only [mem_preimage,hit,mem_ofPred_eq,mem_iUnion]
      constructor
      · rintro ⟨b,hb,hbU⟩
        rw [hG x] at hb
        obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
        exact ⟨n,hbU⟩
      · rintro ⟨n,hn⟩
        exact ⟨a x ^ n,(hG x).symm ▸ Subgroup.zpow_mem_zpowers _ _,hn⟩
    rw [he]
    exact MeasurableSet.iUnion (fun n => hU.preimage ((continuous_zpow n).measurable.comp ha))
  have hm : @Measurable X SubgroupState inferInstance (MeasurableSpace.generateFrom chabautySubbasis)
      (fun x => (Gamma x).val) := by
    apply measurable_generateFrom
    rintro S (⟨U,hU,rfl⟩ | ⟨K,hK,rfl⟩)
    · exact hh U hU.measurableSet
    · have he : miss K=(hit K)ᶜ := by
        ext G
        simp only [miss,hit,mem_ofPred_eq,mem_compl_iff,Set.disjoint_iff_inter_eq_empty,
          Set.not_nonempty_iff_eq_empty]
      rw [he,preimage_compl]
      exact (hh K hK.isClosed.measurableSet).compl
  have hb : (inferInstance : MeasurableSpace SubgroupState)=
      MeasurableSpace.generateFrom chabautySubbasis := borel_eq_generateFrom_of_subbasis rfl
  have hm' : Measurable (fun x => (Gamma x).val) := by rwa [←hb] at hm
  exact hm'.subtype_mk

theorem continuous_physical_diagonal : Continuous (fun L : ℝ => diagonal L) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  fin_cases i <;> fin_cases k
  · change Continuous (fun L : ℝ => Real.exp (L/2))
    fun_prop
  · change Continuous (fun _L : ℝ => (0:ℝ))
    exact continuous_const
  · change Continuous (fun _L : ℝ => (0:ℝ))
    exact continuous_const
  · change Continuous (fun L : ℝ => (Real.exp (L/2))⁻¹)
    exact (Real.continuous_exp.comp (continuous_id.div_const 2)).inv₀ (fun L => Real.exp_ne_zero _)

/-- The SAME standard cylinder used by the original U_{j,L}. -/
theorem measurable_hyperbolicModel :
    Measurable (fun L : Ioi (0:ℝ) => hyperbolicModel L.val L.property) := by
  apply measurable_cyclic_surface_family _ (fun L => projectSL (diagonal L.val))
  · exact (QuotientGroup.continuous_mk.comp
      (continuous_physical_diagonal.comp continuous_subtype_val)).measurable
  · intro L
    exact hyperbolicModel_group L.val L.property

end WP.V5.Local.AnnularBorel
