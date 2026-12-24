import Papers.WP.Proof.RandomGeometry.V5BCNative.StarPrefixCutoff.MeasuredBalls
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixDelta.WholeDelta
import Papers.WP.Proof.RandomGeometry.V5BCNative.PackedTrace.SigmaProduct
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySidePriorProposal.FiniteRecipe

/-! Literal attachment of the SAME complete root and SAME full strict
pi/2 Source. No default infinite object is assigned to a cemetery. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPrefixGeometry
open Common VertexRoot StarFactor PackedTrace StarPrefixCarrier
open WP.V5.Brownian.BC.Geometry

def attachSource (C : CompleteDecoration) (w : Spine (Real.pi/2)) : InfiniteStarSeed :=
  ⟨C.1,(C.2.1,⟨C.2.2.1,(C.2.2.2,w)⟩)⟩

lemma measurable_attachSource : Measurable (fun q : CompleteDecoration × Spine (Real.pi/2) =>
    attachSource q.1 q.2) := by
  have hm : Measurable (fun q : Spine (Real.pi/2) × CompleteDecoration => attachSource q.2 q.1) := by
    apply measurable_prod_sigma_sections
    intro p
    let f : ((Coordinates p.shape × PatchRootMark p) × Spine (Real.pi/2)) ×
        (Σ I : BlackPort p,OtherChildren p I) → InfiniteStarSeed :=
      fun q => ⟨p,(q.1.1,⟨q.2.1,(q.2.2,q.1.2)⟩)⟩
    have hf : Measurable f := by
      apply measurable_prod_sigma_sections
      intro I
      exact (WP.V5.BC.measurable_sigma_inclusion p).comp
        (measurable_fst.fst.prodMk ((WP.V5.BC.measurable_sigma_inclusion I).comp
          (measurable_snd.prodMk measurable_fst.snd)))
    have hs : Measurable (fun q : Spine (Real.pi/2) ×
        ((Coordinates p.shape × PatchRootMark p) × (Σ I : BlackPort p,OtherChildren p I)) =>
          ((q.2.1,q.1),q.2.2)) :=
      (measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd
    exact hf.comp hs
  exact hm.comp measurable_swap

lemma actual_attach_source (C : CompleteDecoration) (w : Spine (Real.pi/2)) :
    (attachSource C w).2.2.2.2=w := rfl

lemma actual_restore_port (p : PatchShape) (I : BlackPort p)
    (d : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p) (w : Spine (Real.pi/2)) :
    finiteSeed (attachSource (completeForPort p I d) w) (d.2 I)=⟨p,d⟩ := by
  classical
  apply congrArg (fun f : FiniteChildren p => (⟨p,(d.1,f)⟩ : FiniteForestSeed))
  funext j
  by_cases hj : j=I
  · subst j
    exact dite_eq_left rfl
  · exact dite_eq_right hj

end WP.V5.Brownian.BC.RootPrefixGeometry
