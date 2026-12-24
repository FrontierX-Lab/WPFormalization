import Papers.WP.Proof.RandomGeometry.V5BCNative.ResidualChildPrefixKernel.Family
import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedChildJoint.Conditional

/-! Literal residual n-M evaluation of the actual countable whole-prefix
coupling family. LiveComplete is the TRUE large-child domain, not a field
postulating a probability or a convergence conclusion. -/
noncomputable section
namespace WP.V5.Brownian.BC.ResidualChildPrefixKernel
open Common Common.Followup VertexRoot StarFactor ChildLaw WholePrefixCoupling
open MeasurePrefixTV MeasureTheory ProbabilityTheory Set

theorem exists_actual_residual_prefix_kernel (S : ClassicalSpineSource halfType) (n h : ℕ) :
    ∃ K : Kernel (LiveComplete n) (MarkedFiniteTree × Spine halfType.val),
      IsMarkovKernel K ∧ ∀ d : LiveComplete n,
        (K d).map Prod.fst=fixedSizeMarkedTreeMeasure halfType.val (n-completeSideMass d.val) ∧
        (K d).map Prod.snd=S.probability ∧
        (K d).real (wholeMismatch halfType h)=
          prefixEventTV halfType (n-completeSideMass d.val) h := by
  obtain ⟨L,_,hL⟩ := exists_actual_whole_prefix_size_kernel halfType S h
  have hm : Measurable (fun d : LiveComplete n => n-completeSideMass d.val) :=
    (measurable_const.sub measurable_completeSideMass).comp measurable_subtype_coe
  let K := L.comap (fun d : LiveComplete n => n-completeSideMass d.val) hm
  have hp (d : LiveComplete n) : 0 < n-completeSideMass d.val := by
    have hd := d.property
    omega
  have hk : IsMarkovKernel K := by
    constructor
    intro d
    exact (hL _ (hp d)).1
  exact ⟨K,hk,fun d => (hL _ (hp d)).2⟩

end WP.V5.Brownian.BC.ResidualChildPrefixKernel
