import Papers.WP.Proof.Geometry.ActualPantsEndpointPair.Frontier
import Papers.WP.Proof.Spectral.Funnel.PingPong.FinitelyGeneratedParabolicGroup
import Papers.WP.Proof.Local.MarkedReference.Classical
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteCutPantsModel.LiftedCoreArea

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsEndpointPair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.FN WP.V5.Local.CoreMarking WP.V5.Local.BorderedWP WP.V5.Local.MarkedReference
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FiniteCutPantsModel WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.QuotientConjugacyProof WP.V5.Spectral.ConjugateExponentProof

/-- Source-facing actual finite-cut endpoint producer. ONE K depends only
on the physical compact waist window, before every actual carrier/cut and
every actual frontier point. Ordinary fixed-reference marking, actual core
interior and finite CORE area are supplied internally. There is no trial,
short-generator, filling, displacement or collision result field. -/
theorem uniform_actual_cut_frontier_pair (d S:ℝ) (hd:0<d) :
    ∃K:ℝ,0<K ∧ ∀(Gamma:SurfaceGroup)(l:SL2Lift (Deck Gamma))
      (Delta:Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
      (hf:OrbitSurface.area Delta univ≠⊤)(F:Finset (Classes.Primitive Delta))
      (hs:∀c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
        (Ico 0 (Classes.length Delta c)))
      (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
      (z:ℍ)(hz:z∈FiniteCut.cutOpen Delta F)
      (_hgroup:FiniteCut.pieceGroup Delta F z=l.group)
      (_hdomain:FiniteCut.pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group)
      (_Q:PeripheralSystem Gamma 2)(bd:BoundarySystem Gamma 1)
      (R:CofiniteSurfaceGroup)(P:PeripheralSystem R.val 3)(_pants:ReferencePants R P 0),
      OriginalBD.geometricGenus Delta F z hz hf hs hd=0→bd.lengths 0∈Icc d S→
      ∀p∈frontier (FiniteCut.pieceDomain Delta F z),
      ∃g2 g3:PSL2,Subgroup.closure ({g2,g3}:Set PSL2)=Gamma.val.group ∧
        (∀g∈({g2,g3}:Set PSL2),IsPrimitiveIn Gamma.val.group g ∧ IsAxial g ∧ dist p (g • p)≤K) ∧
        ¬IsCyclic Gamma.val.group := by
  obtain ⟨K,hK,hPair⟩:=uniform_actual_marked_frontier_pair d S hd
  refine ⟨K,hK,?_⟩
  intro Gamma l Delta iD iF hf F hs hd z hz hgroup hdomain Q bd R P pants hg hL p hp
  obtain ⟨M⟩:=Classical.fixed_reference_marking Gamma l Delta hf F hs hd z hz hgroup hdomain Q bd R P pants hg
  obtain ⟨hInt,hFinite⟩:=finite_cut_core_normal_data Gamma l Delta hf F z hz hgroup hdomain
  rw [hdomain] at hp
  obtain ⟨g2,g3,hgen,hAll⟩:=hPair Gamma Q bd hL R P pants M hInt hFinite p hp
  refine ⟨g2,g3,hgen,hAll,?_⟩
  obtain ⟨C,hC,_⟩:=actual_marked_boundary_normalization Gamma Q bd R P pants M hInt hFinite
  intro hCyclic
  let _:=hCyclic
  let e:=conjugateDeckEquiv Gamma (sourceParabolicAtWaist (bd.lengths 0) (bd.lengths_pos 0)) C hC
  exact sourceParabolicAtWaist_noncyclic _ _ (isCyclic_of_surjective e.toMonoidHom e.surjective)

end WP.V5.Stage1.PantsEndpointPair
