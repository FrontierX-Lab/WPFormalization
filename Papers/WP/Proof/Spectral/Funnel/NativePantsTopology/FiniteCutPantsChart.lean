import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.RetainedStandardPants
import Papers.WP.Proof.Geometry.ActualFiniteCutOriginalBordered
import Papers.WP.Proof.Topology.ActualFiniteCutPhysicalPrimitiveBoundary

/-! OWN extraction of the boundary-aware standard03 deletion chart from the
proved SAME actual finite cut and its genuine geometric-genus semantics. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Spectral.NativePantsBoundaryProof
open Set WP.Topology WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.FiniteCut

theorem actual_finitecut_pants_boundary_chart (Delta : Subgroup SL(2,ℝ))
    [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z ∈ cutOpen Delta F)
    (hf : OrbitSurface.area Delta univ ≠ ⊤)
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (hg : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).genus=0)
    (hn : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).cusps=2)
    (hb : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).boundaries=1) :
    ∃ physical : StandardPantsBoundaryComponent,
    ∃ E : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).surface.Point ≃ₜ
        RetainedPants physical,
      ∀ p, p ∈ intrinsicBoundary (OriginalBD.borderedGeometry Delta F z hz hf hs hd) ↔
        (E p).val ∈ StandardPantsBoundary := by
  classical
  change OriginalBD.geometricGenus Delta F z hz hf hs hd=0 at hg
  change Nat.card (ParabolicCuspClass (pieceGroup Delta F z))=2 at hn
  change Nat.card (ConnectedComponents (boundary (pieceGroup Delta F z) (pieceDomain Delta F z)))=1 at hb
  have spec := OriginalBD.geometricGenus_spec Delta F z hz hf hs hd
  rw [hg] at spec
  obtain ⟨Bfree,m,U,_hBF,_hgen,hm,_heuler,_hunique,P,_hP,SB,_hSB,L,_hL,hZ,hlabel,E,_hE,hphysical⟩ := spec
  have hm3 : m=3 := by omega
  clear hm
  subst m
  let Z := U.homeomorph '' CuspPush.neckSet Delta F z hz hf hs hd
  have hZsub : Z ⊆ StandardPantsBoundary := by
    intro x hx
    change x ∈ U.homeomorph '' CuspPush.neckSet Delta F z hz hf hs hd at hx
    rw [hZ] at hx
    obtain ⟨c,u,rfl⟩ := mem_iUnion.mp hx
    exact (SB ⟨Sum.inr c,u⟩).property
  have : Subsingleton (ConnectedComponents (boundary (pieceGroup Delta F z) (pieceDomain Delta F z))) :=
    (Nat.card_eq_one_iff_unique.mp hb).1
  obtain ⟨a⟩ := (Nat.card_eq_one_iff_unique.mp hb).2
  have hset : Zᶜ=retainedPantsSet (L.symm (Sum.inl a)) :=
    deleted_complement_eq_retained a Z hZsub L hlabel
  let E' := E.trans (Homeomorph.setCongr hset)
  refine ⟨L.symm (Sum.inl a),E',?_⟩
  intro p
  rw [IntrinsicBoundary.intrinsicBoundary_eq Delta F z hz hf hs hd]
  exact hphysical p

end WP.V5.Spectral.NativePantsBoundaryProof
