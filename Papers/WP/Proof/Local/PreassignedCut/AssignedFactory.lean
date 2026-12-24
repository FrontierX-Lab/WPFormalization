import Papers.WP.Proof.Local.PreassignedCut.NativeImages
import Papers.WP.Proof.Local.IntrinsicLift.CoreGroups
import Papers.WP.Proof.Local.ActualNativeCutFibre.Effective
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.FiniteCut
import Papers.WP.Proof.Local.CoreSL.TraceCut
import Papers.WP.Proof.Critical.ShortConfigurationRecordingComponents
import Papers.WP.Proof.Geometry.ActualCorePI1.PieceGroupMap
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCore

/-! A PREASSIGNED actual ordered cut supplies its genuine finite-cut factory.
Its physical component is identified by actual component topology and the
normal oriented projection, never by assuming the desired same-image result. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
universe u v w z
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.PreassignedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.WordLines WP.V5.Local.CoreSL WP.V5.ActualCutFibres WP.V5.IntrinsicLift
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.ActualCutFibre WP.Critical.ShortConfiguration
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _=>0))
  (kappa : Fin r→H.Primitive g n X) (hkappa : T.orbitMem o X kappa)
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X

/-- Only the SAME preassigned actual edges enter this catalogue. -/
def physicalCut : Finset (B).curves.Primitive :=
  Finset.univ.image (fun i=>A.primitiveEquiv g n X (kappa i))

include T AC o hkappa in
theorem physicalCut_simple : ∀gamma∈physicalCut A X kappa,SimpleTrace B gamma := by
  intro gamma hg
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hg
  exact (AC.simple_iff g n X _).mp (T.orbit_simple o X kappa hkappa i)

include T AC o hkappa in
theorem physicalCut_disjoint : ∀gamma∈physicalCut A X kappa,∀delta∈physicalCut A X kappa,
    gamma≠delta→Disjoint ((B).curves.trace gamma) ((B).curves.trace delta) := by
  intro gamma hg delta hd hne
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hg
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hd
  have hij : i≠j := fun he=>hne (congrArg (fun i=>A.primitiveEquiv g n X (kappa i)) he)
  exact (AC.disjoint_iff g n X _ _ ((T.orbit_injective o X kappa hkappa).ne hij)).mp
    (T.orbit_disjoint o X kappa hkappa i j hij)

theorem physicalCut_carrier : carrier B (physicalCut A X kappa)=
    ⋃i,(B).curves.trace (A.primitiveEquiv g n X (kappa i)) := by
  ext p
  constructor
  · intro hp0
    obtain ⟨gamma,hg,hp⟩:=mem_iUnion₂.mp hp0
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hg
    exact mem_iUnion.mpr ⟨i,hp⟩
  · intro hp
    obtain ⟨i,hi⟩:=mem_iUnion.mp hp
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hi⟩

variable (l : SL2Lift (sourceDeck (A.model g n X).surface))
local instance assignedFactoryDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance assignedFactoryFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)

include AC in
theorem physicalCutOpen_iff (x : ℍ) : x∈cutOpen l.group F ↔ (B).surface.project x∈cutComplement A kappa := by
  rw [cutOpen_eq (B).surface hc (B).curves l (physicalCut A X kappa)]
  change (¬(B).surface.project x∈carrier B (physicalCut A X kappa))↔_
  rw [physicalCut_carrier A X kappa]
  simp only [mem_iUnion,not_exists]
  rfl

/-- The actual component of THIS original cut is precisely the given
normal piece's entire physical interior. No image equality is an input. -/
theorem preassigned_sourceImage
    (C : CutComponentRealization A T o X kappa hkappa) (c : Fin (T.cut o).components)
    (aC : PSL2) (hpC : ∀v∈(C.piece c).model.surface.domain,
      (C.piece c).point ((C.piece c).model.surface.project v)=(B).surface.project (aC • v))
    (w : ℍ) (hw : w∈interior (C.piece c).model.surface.domain) :
    (aC • w∈cutOpen l.group F) ∧
      sourceImage B hc l F (aC • w)=(C.piece c).point '' intrinsicInterior (C.piece c).model := by
  let Y:=(C.piece c).point '' intrinsicInterior (C.piece c).model
  let z:=aC • w
  have hzY : (B).surface.project z∈Y :=
    ⟨(C.piece c).model.surface.project w,⟨w,hw,rfl⟩,hpC w (interior_subset hw)⟩
  have hYCut : Y⊆cutComplement A kappa := by
    intro p hp
    change p∈(C.piece c).point '' intrinsicInterior (C.piece c).model at hp
    rw [C.image_eq] at hp
    exact hp.choose
  have hz : z∈cutOpen l.group F := (physicalCutOpen_iff A T AC X kappa l z).mpr (hYCut hzY)
  refine ⟨hz,?_⟩
  have hne : (sourceImage B hc l F z).Nonempty := by
    rw [sourceImage_eq B hc l F z]
    exact ⟨(B).surface.project z,z,mem_cutComponent l.group F z hz,rfl⟩
  have hpre : IsPreconnected (sourceImage B hc l F z) := by
    rw [sourceImage_eq B hc l F z]
    exact isPreconnected_connectedComponentIn.image _
      (CoreCover.source_projection_continuous (B).surface hc).continuousOn
  have hav : sourceImage B hc l F z⊆cutComplement A kappa := by
    rw [sourceImage_eq B hc l F z]
    rintro _ ⟨x,hx,rfl⟩
    exact (physicalCutOpen_iff A T AC X kappa l x).mp (cutComponent_subset l.group F z hx)
  obtain ⟨d,hsub,_⟩:=cut_realization_unique_piece C _ hne hpre hav
  have hzS : (B).surface.project z∈sourceImage B hc l F z := by
    rw [sourceImage_eq B hc l F z]
    exact ⟨z,mem_cutComponent l.group F z hz,rfl⟩
  have hdc : d=c := by
    have hpD:=hsub hzS
    change (B).surface.project z∈(C.piece c).point '' intrinsicInterior (C.piece c).model at hzY
    rw [C.image_eq] at hpD hzY
    exact hpD.choose_spec.symm.trans hzY.choose_spec
  have hSU : sourceImage B hc l F z⊆Y := by
    intro p hp
    have he:=hsub hp
    rw [hdc] at he
    exact he
  have hL : liftedInterior B (C.piece c) aC⊆cutComponent l.group F z := by
    apply (liftedInterior_preconnected B (C.piece c) aC).subset_connectedComponentIn ⟨w,hw,rfl⟩
    rintro _ ⟨v,hv,rfl⟩
    apply (physicalCutOpen_iff A T AC X kappa l _).mpr
    apply hYCut
    exact ⟨(C.piece c).model.surface.project v,⟨v,hv,rfl⟩,hpC v (interior_subset hv)⟩
  apply le_antisymm hSU
  rintro p ⟨q,⟨v,hv,rfl⟩,hp⟩
  rw [sourceImage_eq B hc l F z]
  exact ⟨aC • v,hL ⟨v,hv,rfl⟩,(hpC v (interior_subset hv)).symm.trans hp⟩

/-- The first actual native core is identified from normal second-core
coordinates plus the PRODUCED lift/domain/group dictionary. No first hCore
is assumed and no fibre or estimate is part of the normal source. -/
theorem source_core_of_normal_same_image
    (B0 : BorderedGeometry.{u,v}) (hB0 : B0.surface.domain=univ)
    (Q0 Q1 : IntrinsicPiece B0)
    (hi0 : (interior Q0.model.surface.domain).Nonempty)
    (hp0 : ∀x∈Q0.model.surface.domain,Q0.point (Q0.model.surface.project x)=B0.surface.project x)
    (a1 : PSL2)
    (hp1 : ∀x∈Q1.model.surface.domain,Q1.point (Q1.model.surface.project x)=B0.surface.project (a1 • x))
    (hY : Q0.point '' intrinsicInterior Q0.model=Q1.point '' intrinsicInterior Q1.model)
    (h0 : DeckRegularity Q0.model.surface) (Gamma : SurfaceGroup)
    (C1 : CoreCoordinateRealization Q1.model.surface Gamma) :
    Q0.model.surface.domain=CoreCover.coreDomain (sourceDeck Q0.model.surface) ∧
      ∃ d : PSL2,(sourceGroup Q0.model.surface h0).val.group.map
        (MulAut.conj d).toMonoidHom=Gamma.val.group := by
  have hp0' : ∀x∈Q0.model.surface.domain,
      Q0.point (Q0.model.surface.project x)=B0.surface.project ((1:PSL2) • x) := by
    intro x hx
    rw [one_smul]
    exact hp0 x hx
  obtain ⟨b,hD,hG⟩:=sameImage_domain_and_deck B0 hB0 Q0 Q1 1 a1 hi0 hp0' hp1 hY
  rw [sourceDeck_eq_of_core _ Gamma C1,map_conj_comp] at hG
  have hG' : (sourceDeck Q0.model.surface).map (MulAut.conj (b:PSL2)).toMonoidHom=
      Gamma.val.group.map (MulAut.conj (a1*C1.coordinate)).toMonoidHom := by
    simpa only [mul_one] using hG
  let d : PSL2 := (a1*C1.coordinate)⁻¹*(b:PSL2)
  have hd : (sourceGroup Q0.model.surface h0).val.group.map (MulAut.conj d).toMonoidHom=
      Gamma.val.group := map_conj_cancel _ _ _ _ hG'
  have hD' : (fun x:ℍ=>(b:PSL2) • x) '' Q0.model.surface.domain=
      (fun x:ℍ=>(a1*C1.coordinate) • x) '' CoreCover.coreDomain Gamma.val.group := by
    rw [C1.domain_eq,image_image] at hD
    simpa only [mul_one,mul_smul] using hD
  have hDd : (fun x:ℍ=>d • x) '' Q0.model.surface.domain=CoreCover.coreDomain Gamma.val.group := by
    apply (Set.image_injective.mpr (MulAction.injective (a1*C1.coordinate)))
    rw [image_image]
    calc
      _ = (fun x:ℍ=>(b:PSL2) • x) '' Q0.model.surface.domain := by
        congr 1
        funext x
        rw [←mul_smul]
        have he : (a1*C1.coordinate)*d=(b:PSL2) := by dsimp only [d];group
        rw [he]
      _ = _ := hD'
  have hCore:=WP.V5.Spectral.QuotientConjugacyProof.conjugate_coreDomain
    (sourceGroup Q0.model.surface h0) Gamma d hd
  have h0Core : Q0.model.surface.domain=CoreCover.coreDomain (sourceDeck Q0.model.surface) :=
    (Set.image_injective.mpr (MulAction.injective d)) (hDd.trans hCore)
  exact ⟨h0Core,d,hd⟩


include o hkappa in
/-- Every normal realization of the PREASSIGNED ordered cut produces its
OWN genuine finite-cut factory, whole native core and conjugacy to the
CURRENT represented group. All witnesses are produced before any test. -/
theorem preassigned_native_factory
    (h : DeckRegularity (B).surface)
    (C : CutComponentRealization A T o X kappa hkappa) (c : Fin (T.cut o).components)
    (aC : PSL2) (hpC : ∀v∈(C.piece c).model.surface.domain,
      (C.piece c).point ((C.piece c).model.surface.project v)=(B).surface.project (aC • v))
    (Gamma : CoreGroup) (coreC : CoreCoordinateRealization (C.piece c).model.surface Gamma.val) :
    let hs:=WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l
      (physicalCut A X kappa) (physicalCut_simple A T AC o X kappa hkappa)
    let hd:=WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l
      (physicalCut A X kappa) (physicalCut_disjoint A T AC o X kappa hkappa)
    let HF:=source_lift_finite_area (B).surface hc l
    ∃ (z : ℍ) (hz : z∈cutOpen l.group F),
      let S:=finiteCutQuotientSurface l.group HF F hs hd z hz
      ∃ (hS : DeckRegularity S) (_hCoreS : S.domain=CoreCover.coreDomain (sourceDeck S)),
        sourceImage B hc l F z=(C.piece c).point '' intrinsicInterior (C.piece c).model ∧
        ∃d:PSL2,(sourceGroup S hS).val.group.map (MulAut.conj d).toMonoidHom=Gamma.val.val.group := by
  dsimp only
  let hs:=WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l
    (physicalCut A X kappa) (physicalCut_simple A T AC o X kappa hkappa)
  let hd:=WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l
    (physicalCut A X kappa) (physicalCut_disjoint A T AC o X kappa hkappa)
  let HF:=source_lift_finite_area (B).surface hc l
  obtain ⟨v,hv⟩:=Gamma.property
  let w:=coreC.coordinate • v
  have hw : w∈interior (C.piece c).model.surface.domain := by
    rw [coreC.domain_eq]
    exact (IsometryEquiv.constSMul coreC.coordinate).toHomeomorph.isOpenMap.image_interior_subset _ ⟨v,hv,rfl⟩
  obtain ⟨hz,hY⟩:=preassigned_sourceImage A T AC o X kappa hkappa l C c aC hpC w hw
  let z:=aC • w
  let S:=finiteCutQuotientSurface l.group HF F hs hd z hz
  let hS:=actual_regularity (sourceGroup (B).surface h) l F z HF hs hd hz
  let Q0:=IntrinsicULift.sourcePiece B hc l (IntrinsicBoundary.intrinsicPiece l.group F z hz HF hs hd)
  have hQ0 : DeckRegularity Q0.model.surface:=⟨hS.discrete,hS.torsionFree⟩
  have hi0 : (interior Q0.model.surface.domain).Nonempty:=pieceDomain_interior_nonempty l.group F z hz
  have hp0 : ∀x∈Q0.model.surface.domain,Q0.point (Q0.model.surface.project x)=(B).surface.project x:=
    CorePI1.sourceCutPoint_project B hc l F hs hd z hz
  have hY0 : Q0.point '' intrinsicInterior Q0.model=(C.piece c).point '' intrinsicInterior (C.piece c).model := by
    change (IntrinsicULift.sourcePiece B hc l (IntrinsicBoundary.intrinsicPiece l.group F z hz HF hs hd)).point '' _=_
    rw [IntrinsicULift.sourcePiece_image,image_image]
    exact (sourcePoint_image_interior B hc l F hs hd z hz).trans hY
  obtain ⟨hCore,d,hdG⟩:=source_core_of_normal_same_image B hc Q0 (C.piece c) hi0 hp0
    aC hpC hY0 hQ0 Gamma.val coreC
  exact ⟨z,hz,hS,hCore,hY,d,hdG⟩

end WP.V5.PreassignedCut
