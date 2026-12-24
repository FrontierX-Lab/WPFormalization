import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.AuthorSeedIntegral
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.ChildSplit

/-! The product of ordinary trees on all leaves restricts to the product off the chosen port. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common P0RootProposal MeasureTheory Set VertexRoot RootForestAddresses
open scoped ENNReal

theorem port_forget_preserving (s : Shape) (i : LeafNodeIndex s) :
    MeasurePreserving
      (fun f : LeafNodeIndex s → FiniteTree =>
        fun j : OtherBlackPort (incomingRedPatch s) ((blackNodeEquiv s).symm i) =>
          f (blackNodeEquiv s j.val))
      (Measure.pi (fun _ : LeafNodeIndex s => criticalTreeMeasure (Real.pi / 2)))
      (Measure.pi (fun _ : OtherBlackPort (incomingRedPatch s) ((blackNodeEquiv s).symm i) =>
        criticalTreeMeasure (Real.pi / 2))) := by
  let _ : IsProbabilityMeasure ordinaryChildLaw :=
    CriticalNormalization.actual_criticalTreeMeasure_probability _ FixedCutProduct.halfType.property
  have hr := measurePreserving_arrowCongr'
    (fun _ : LeafNodeIndex s => ordinaryChildLaw)
    (fun _ : BlackPort (incomingRedPatch s) => ordinaryChildLaw)
    (blackNodeEquiv s).symm (MeasurableEquiv.refl FiniteTree)
    (fun _ => MeasurePreserving.id ordinaryChildLaw)
  have hs := StarFactor.childrenSplit_measurePreserving (incomingRedPatch s)
    ((blackNodeEquiv s).symm i)
  exact measurePreserving_snd.comp (hs.comp hr)

theorem measurable_port_tuple (p : PatchShape) (I : BlackPort p) :
    Measurable (fun z : Coordinates p.shape × (OtherBlackPort p I → FiniteTree) ×
        Spine (Real.pi / 2) => (⟨p,z.1,I,z.2⟩ : RootInfiniteSeed)) :=
  (WP.V5.BC.measurable_sigma_inclusion p).comp
    (measurable_fst.prodMk ((WP.V5.BC.measurable_sigma_inclusion I).comp measurable_snd))

theorem measurable_sourceGraft : Measurable sourceGraft := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  have hm : Measurable (fun z : LeafNodeIndex s × Coordinates s ×
      (LeafNodeIndex s → FiniteTree) × Spine (Real.pi / 2) =>
        graftSeed s z.2.1 z.1 z.2.2.1 z.2.2.2) := by
    apply measurable_from_prod_countable_right
    intro i
    exact (measurable_port_tuple (incomingRedPatch s) ((blackNodeEquiv s).symm i)).comp
      (measurable_fst.prodMk (((port_forget_preserving s i).measurable.comp
        measurable_snd.fst).prodMk measurable_snd.snd))
  exact hm.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

end WP.V5.Brownian.BC.P0AuthorRebase
