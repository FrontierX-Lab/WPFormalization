import Papers.WP.Proof.RandomGeometry.V5BCNative.ResidualChildPrefixKernel.Residual
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.WPMarkedPrefix

/-! The auxiliary uniform nonroot tip never replaces the ACTUAL child.
Forgetting it gives exactly the already identified conditioned child law.
Final statements expose raw measures/kernels and keep all choice in proof. -/
noncomputable section
namespace WP.V5.Brownian.BC.ResidualChildPrefixKernel
open Common Common.Followup VertexRoot StarFactor ChildLaw WholePrefixCoupling
open MeasurePrefixTV MeasureTheory ProbabilityTheory Set

def forgetTip (q : MarkedFiniteTree) : FiniteTree := ⟨q.1,q.2.1⟩

theorem measurable_forgetTip : Measurable forgetTip := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  exact (WP.V5.BC.measurable_sigma_inclusion s).comp measurable_fst

lemma actual_attachUniformTip_forget (t : FiniteTree) :
    (Geometry.attachUniformTip t).map forgetTip=Measure.dirac t := by
  let : IsProbabilityMeasure (uniformTip t.1) := by
    rw [←legacy_uniformTip]
    infer_instance
  have hm : Measurable (fun i : Fin t.1.numLeaves => (⟨t.1,(t.2,i)⟩ : MarkedFiniteTree)) :=
    (WP.V5.BC.measurable_sigma_inclusion t.1).comp (measurable_const.prodMk measurable_id)
  rw [Geometry.attachUniformTip,Measure.map_map measurable_forgetTip hm]
  change (uniformTip t.1).map (fun _ => t)=_
  simp

lemma actual_fixedSizeMarked_forget (θ : ℝ) (m : ℕ) :
    (fixedSizeMarkedTreeMeasure θ m).map forgetTip=fixedSizeTreeMeasure θ m := by
  have hd : Measurable (fun q : MarkedFiniteTree => Measure.dirac (forgetTip q)) :=
    Measure.measurable_dirac.comp measurable_forgetTip
  rw [←Measure.bind_dirac_eq_map _ measurable_forgetTip,
    ←Geometry.fixedSizeTreeMeasure_attachUniformTip θ m,
    Measure.bind_bind Geometry.measurable_attachUniformTip.aemeasurable hd.aemeasurable]
  simp_rw [Measure.bind_dirac_eq_map _ measurable_forgetTip,actual_attachUniformTip_forget]
  exact Measure.bind_dirac

/-- Actual conditional child, actual full strict pi/2 Source, and exact
whole-prefix mismatch on the TRUE residual n-M. No measurable coupling
assumption, free child law, rate or monotonicity premise is introduced. -/
theorem exists_actual_conditioned_child_prefix_kernel (S : ClassicalSpineSource halfType)
    (n h : ℕ) :
    ∃ K : Kernel (LiveComplete n) (MarkedFiniteTree × Spine halfType.val),
      IsMarkovKernel K ∧ ∀ d : LiveComplete n,
        (K d).map Prod.fst=fixedSizeMarkedTreeMeasure halfType.val (n-completeSideMass d.val) ∧
        (K d).map (fun q => forgetTip q.1)=conditionedChild (n-completeSideMass d.val) ∧
        (K d).map Prod.snd=S.probability ∧
        (K d).real (wholeMismatch halfType h)=prefixEventTV halfType (n-completeSideMass d.val) h := by
  obtain ⟨K,hK,hprops⟩ := exists_actual_residual_prefix_kernel S n h
  refine ⟨K,hK,?_⟩
  intro d
  obtain ⟨hf,hs,he⟩ := hprops d
  refine ⟨hf,?_,hs,he⟩
  have hp : 0 < n-completeSideMass d.val := by have := d.property;omega
  have hu := congrArg (fun μ : Measure MarkedFiniteTree => μ.map forgetTip) hf
  rw [Measure.map_map measurable_forgetTip measurable_fst,actual_fixedSizeMarked_forget] at hu
  exact hu.trans (conditionedChild_eq_fixedSize _ hp).symm

end WP.V5.Brownian.BC.ResidualChildPrefixKernel
