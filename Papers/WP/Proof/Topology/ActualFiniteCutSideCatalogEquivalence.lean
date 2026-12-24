import Papers.WP.Proof.Topology.ActualFiniteCutTwoSidedAdjacency

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology Pointwise
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge ConvexDomain Axial GlobalFactory RegionCompletion
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

include hs hd in
/-- The converse catalog fiber theorem is proved for arbitrary original lifts. -/
theorem signature_eq_of_component (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (i j : BoundaryCutLift Δ F z)
    (he : boundaryCutLiftComponent Δ F z i = boundaryCutLiftComponent Δ F z j) :
    boundaryCutLiftSignature Δ F z i = boundaryCutLiftSignature Δ F z j := by
  let Γ := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  let hI := pieceDomain_invariant Δ F z
  let hC := pieceDomain_closed Δ F z
  let hG := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  have hjP : range (conjugateAxis (liftFrame Δ j.val.1.val j.val.2)) ⊆ frontier C := by
    rw [← axisLift_eq_normalized]
    exact j.property
  have hp : boundaryCutLiftPoint Δ F z i ∈
      connectedComponent (boundaryCutLiftPoint Δ F z j) :=
    ConnectedComponents.coe_eq_coe'.mp he
  rw [← boundaryLineTrace_eq_component Γ C hI hC hG _ hjP
    (boundaryCutLiftPoint Δ F z j) (boundaryCutLiftPoint_mem_trace Δ F z j)] at hp
  obtain ⟨t, ht⟩ := (boundaryLineTrace_mem_iff Γ C hI hC _ hjP _).mp hp
  change OrbitSurface.projection Γ (conjugateAxis (liftFrame Δ j.val.1.val j.val.2) t) =
    OrbitSurface.projection Γ (conjugateAxis (liftFrame Δ i.val.1.val i.val.2) 0) at ht
  obtain ⟨η, hη⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp ht.symm
  obtain ⟨θ, hθ, hθη⟩ := Subgroup.mem_map.mp η.property
  have hθpoint : (θ : SL(2, ℝ)) • conjugateAxis (liftFrame Δ i.val.1.val i.val.2) 0 =
      conjugateAxis (liftFrame Δ j.val.1.val j.val.2) t := by
    change (θ : SL(2, ℝ)) = (η : SL(2, ℝ)) at hθη
    rw [hθη]
    exact hη
  rcases i with ⟨⟨c, γ⟩, hi⟩
  rcases j with ⟨⟨d, δ⟩, hj⟩
  let y := conjugateAxis (liftFrame Δ d.val δ) t
  have hyi : y ∈ axisLift Δ c.val (θ * γ) := by
    rw [axisLift_eq_normalized]
    refine ⟨0, ?_⟩
    simpa only [y, conjugateAxis, liftFrame, Subgroup.coe_mul, mul_smul] using hθpoint
  have hyj : y ∈ axisLift Δ d.val δ :=
    (axisLift_eq_normalized Δ d.val δ).symm ▸ mem_range_self t
  have hcd : c = d := by
    apply Subtype.ext
    by_contra hne
    have hci : OrbitSurface.projection Δ y ∈ Classes.trace Δ c.val :=
      (projection_axisLift Δ c.val (θ * γ)) ▸ ⟨y, hyi, rfl⟩
    have hdj : OrbitSurface.projection Δ y ∈ Classes.trace Δ d.val :=
      (projection_axisLift Δ d.val δ) ▸ ⟨y, hyj, rfl⟩
    exact Set.disjoint_left.mp (hd c.val c.property d.val d.property hne) hci hdj
  subst d
  have hline := axisLift_eq_of_meet Δ c.val (hs c.val c.property) (θ * γ) δ ⟨y, hyi, hyj⟩
  let ρ := θ * γ * δ⁻¹
  have hpres (u : ℝ) : (ρ : SL(2, ℝ)) • conjugateAxis (liftFrame Δ c.val δ) u ∈
      range (conjugateAxis (liftFrame Δ c.val δ)) := by
    rw [← axisLift_eq_normalized, ← hline, axisLift_eq_normalized]
    refine ⟨u, ?_⟩
    simp only [ρ, conjugateAxis, liftFrame, Subgroup.coe_mul, Subgroup.coe_inv,
      mul_smul, inv_smul_smul]
  have hρsign := (line_stabilizer_real_sign Δ (liftFrame Δ c.val δ) ρ hpres
    ((ρ⁻¹ : Δ) • z)).1
  have hθinv : θ⁻¹ • z ∈ cutComponent Δ F z := by
    have heU := (pieceStabilizer Δ F z).inv_mem hθ
    change (fun p : ℍ => θ⁻¹ • p) '' cutComponent Δ F z = cutComponent Δ F z at heU
    exact heU.subset ⟨z, mem_cutComponent Δ F z hz, rfl⟩
  have hγside : boundaryAxisAffine (liftFrame Δ c.val γ) (klein (θ⁻¹ • z)) < 0 ↔
      boundaryAxisAffine (liftFrame Δ c.val γ) (klein z) < 0 := by
    have h := component_oriented_strict Δ F z hz c.val c.property γ _ hθinv
    by_cases hn : boundaryAxisAffine (liftFrame Δ c.val γ) (klein z) < 0
    · simpa only [centerOrientedAffine, hn, ite_true, iff_true] using h
    · have hp : 0 < boundaryAxisAffine (liftFrame Δ c.val γ) (klein (θ⁻¹ • z)) := by
        simpa only [centerOrientedAffine, hn, ite_false,
          ContinuousAffineMap.neg_apply, neg_lt_zero] using h
      exact iff_of_false (not_lt_of_gt hp) hn
  have hframe : (liftFrame Δ c.val δ)⁻¹ • ((ρ⁻¹ : Δ) • z) =
      (liftFrame Δ c.val γ)⁻¹ • (θ⁻¹ • z) := by
    have hm : (liftFrame Δ c.val δ)⁻¹ * ((ρ⁻¹ : Δ) : SL(2, ℝ)) =
        (liftFrame Δ c.val γ)⁻¹ * ((θ⁻¹ : Δ) : SL(2, ℝ)) := by
      dsimp only [ρ, liftFrame]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    change (liftFrame Δ c.val δ)⁻¹ • (((ρ⁻¹ : Δ) : SL(2, ℝ)) • z) =
      (liftFrame Δ c.val γ)⁻¹ • (((θ⁻¹ : Δ) : SL(2, ℝ)) • z)
    rw [← mul_smul, ← mul_smul, hm]
  have hsign : cutLiftSide Δ z c.val γ = cutLiftSide Δ z c.val δ := by
    apply decide_eq_decide.mpr
    rw [boundaryAffine_neg_iff, boundaryAffine_neg_iff] at hγside ⊢
    change ((liftFrame Δ c.val δ)⁻¹ • ((ρ : SL(2, ℝ)) •
      (((ρ⁻¹ : Δ) : SL(2, ℝ)) • z))).re < 0 ↔ _ at hρsign
    simp only [Subgroup.coe_inv, smul_inv_smul] at hρsign
    rw [hframe] at hρsign
    exact hγside.symm.trans hρsign.symm
  exact Prod.ext rfl hsign

theorem catalog_signature (z : ℍ) (hz : z ∈ cutOpen Δ F) (i : BoundaryCutLift Δ F z) :
    finiteCutSideEmbedding Δ F hs hd z hz (boundaryCutLiftComponent Δ F z i) =
      boundaryCutLiftSignature Δ F z i :=
  signature_eq_of_component Δ F hs hd z hz _ i
    (boundaryComponentLift_spec Δ F hs hd z hz _)

/-- This is the actual ambient component of the given original point. -/
def factoryVertex (z : ℍ) (hz : z ∈ cutOpen Δ F) : Components Δ F :=
  ConnectedComponents.mk ⟨OrbitSurface.projection Δ z, hz⟩

theorem factory_image_eq (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    ambientComponentImage Δ F z = componentImage Δ F (factoryVertex Δ F z hz) := by
  have hpv : OrbitSurface.projection Δ z ∈ componentImage Δ F (factoryVertex Δ F z hz) :=
    (componentImage_iff Δ F _ ⟨_, hz⟩).mpr rfl
  exact ambient_images_eq_of_meet Δ F z (GlobalFactory.lift Δ F (factoryVertex Δ F z hz)) hz
    ⟨_, ⟨z, mem_cutComponent Δ F z hz, rfl⟩, hpv⟩

def factoryTransporter (z : ℍ) (hz : z ∈ cutOpen Δ F) : Δ :=
  sameImageTransporter Δ F F z (GlobalFactory.lift Δ F (factoryVertex Δ F z hz)) hz
    (factory_image_eq Δ F z hz)

theorem factoryTransporter_spec (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    (fun p : ℍ => factoryTransporter Δ F z hz • p) '' cutComponent Δ F z =
      cutComponent Δ F (GlobalFactory.lift Δ F (factoryVertex Δ F z hz)) :=
  sameImageTransporter_spec Δ F F z (GlobalFactory.lift Δ F (factoryVertex Δ F z hz)) hz
    (factory_image_eq Δ F z hz)

def factoryPointTransport (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    Space (pieceGroup Δ F z) (pieceDomain Δ F z) ≃ᵢ
      Space (groupAt Δ F (factoryVertex Δ F z hz))
        (pieceDomain Δ F (GlobalFactory.lift Δ F (factoryVertex Δ F z hz))) :=
  closedPieceConjugacy Δ F F z (GlobalFactory.lift Δ F (factoryVertex Δ F z hz))
    (factoryTransporter Δ F z hz) (factoryTransporter_spec Δ F z hz)

theorem factoryPointTransport_ambient (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (p : Space (pieceGroup Δ F z) (pieceDomain Δ F z)) :
    closedPieceAmbientMap Δ F (GlobalFactory.lift Δ F (factoryVertex Δ F z hz))
      (factoryPointTransport Δ F z hz p) = closedPieceAmbientMap Δ F z p :=
  closedPieceConjugacy_ambient Δ F F z (GlobalFactory.lift Δ F (factoryVertex Δ F z hz))
    (factoryTransporter Δ F z hz) (factoryTransporter_spec Δ F z hz) p

theorem factoryPointTransport_boundary (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (p : Space (pieceGroup Δ F z) (pieceDomain Δ F z)) :
    p ∈ boundary (pieceGroup Δ F z) (pieceDomain Δ F z) ↔
      factoryPointTransport Δ F z hz p ∈ boundary (groupAt Δ F (factoryVertex Δ F z hz))
        (pieceDomain Δ F (GlobalFactory.lift Δ F (factoryVertex Δ F z hz))) :=
  closedPieceConjugacy_boundary Δ F F z (GlobalFactory.lift Δ F (factoryVertex Δ F z hz))
    (factoryTransporter Δ F z hz) (factoryTransporter_spec Δ F z hz) p

theorem factoryPointTransport_project (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (x : pieceDomain Δ F z) :
    (factoryPointTransport Δ F z hz (restrictedProjection (pieceGroup Δ F z)
      (pieceDomain Δ F z) x)).val = OrbitSurface.projection
        (groupAt Δ F (factoryVertex Δ F z hz)) (factoryTransporter Δ F z hz • x.val) := rfl

include hs hd in
/-- The chosen factory lift receives the entire local chamber by the proved transporter. -/
theorem exists_factory_signed_lift (c : Classes.Primitive Δ) (hc : c ∈ F) (b : Bool) :
    ∃ v : Components Δ F, ∃ γ : Δ,
      axisLift Δ c γ ⊆ frontier (pieceDomain Δ F (GlobalFactory.lift Δ F v)) ∧
        cutLiftSide Δ (GlobalFactory.lift Δ F v) c γ = b := by
  obtain ⟨z, hz, hside, hL⟩ := exists_adjacent_signed_chamber Δ F hs hd c hc b
  let v := factoryVertex Δ F z hz
  let γ := factoryTransporter Δ F z hz
  have hU := factoryTransporter_spec Δ F z hz
  have hC := translated_domain Δ F F z (GlobalFactory.lift Δ F v) γ hU
  have hfront := (Homeomorph.smul γ).image_frontier (pieceDomain Δ F z)
  change (fun p : ℍ => γ • p) '' frontier (pieceDomain Δ F z) =
    frontier ((fun p : ℍ => γ • p) '' pieceDomain Δ F z) at hfront
  rw [hC] at hfront
  have hγL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F (GlobalFactory.lift Δ F v)) := by
    intro y hy
    obtain ⟨t, rfl⟩ := (mem_axisLift Δ c γ y).mp hy
    exact hfront.subset ⟨_, hL ((mem_axisLift Δ c 1 _).mpr ⟨t, by simp⟩), rfl⟩
  have hγz := hU.subset ⟨z, mem_cutComponent Δ F z hz, rfl⟩
  have hn := component_oriented_strict Δ F (GlobalFactory.lift Δ F v) (lift_mem Δ F v)
    c hc γ _ hγz
  have hsame : cutLiftSide Δ (GlobalFactory.lift Δ F v) c γ = cutLiftSide Δ z c 1 := by
    have he : boundaryAxisAffine (liftFrame Δ c γ) (klein (γ • z)) < 0 ↔
        boundaryAxisAffine (liftFrame Δ c 1) (klein z) < 0 := by
      rw [boundaryAffine_neg_iff, boundaryAffine_neg_iff]
      simp only [liftFrame, Subgroup.coe_one, one_mul]
      change ((((γ : SL(2, ℝ)) * classAxisFrame Δ c)⁻¹) •
        ((γ : SL(2, ℝ)) • z)).re < 0 ↔ ((classAxisFrame Δ c)⁻¹ • z).re < 0
      rw [mul_inv_rev, mul_smul, inv_smul_smul]
    apply decide_eq_decide.mpr
    by_cases h : boundaryAxisAffine (liftFrame Δ c γ) (klein (GlobalFactory.lift Δ F v)) < 0
    · have hzneg : boundaryAxisAffine (liftFrame Δ c γ) (klein (γ • z)) < 0 := by
        simpa only [centerOrientedAffine, h, ite_true] using hn
      exact iff_of_true h (he.mp hzneg)
    · have hzpos : 0 < boundaryAxisAffine (liftFrame Δ c γ) (klein (γ • z)) := by
        simpa only [centerOrientedAffine, h, ite_false,
          ContinuousAffineMap.neg_apply, neg_lt_zero] using hn
      exact iff_of_false h (fun hh => (not_lt_of_gt hzpos) (he.mpr hh))
  exact ⟨v, γ, hγL, hsame.trans hside⟩

theorem globalSideMap_surjective : Function.Surjective (globalSideMap Δ F hs hd) := by
  rintro ⟨c, b⟩
  obtain ⟨v, γ, hL, hside⟩ := exists_factory_signed_lift Δ F hs hd c.val c.property b
  let i : BoundaryCutLift Δ F (GlobalFactory.lift Δ F v) := ⟨(c, γ), hL⟩
  refine ⟨⟨v, boundaryCutLiftComponent Δ F (GlobalFactory.lift Δ F v) i⟩, ?_⟩
  change finiteCutSideEmbedding Δ F hs hd _ _ _ = _
  rw [catalog_signature Δ F hs hd _ (lift_mem Δ F v) i]
  exact Prod.ext rfl hside

def globalSideEquiv :
    (Σ v : Components Δ F, ConnectedComponents
      (boundary (groupAt Δ F v) (pieceDomain Δ F (GlobalFactory.lift Δ F v)))) ≃ F × Bool :=
  Equiv.ofBijective (globalSideMap Δ F hs hd)
    ⟨globalSideMap_injective Δ F hs hd, globalSideMap_surjective Δ F hs hd⟩

theorem globalSideEquiv_forward (v : Components Δ F) (k : ConnectedComponents
    (boundary (groupAt Δ F v) (pieceDomain Δ F (GlobalFactory.lift Δ F v)))) :
    globalSideEquiv Δ F hs hd ⟨v, k⟩ =
      finiteCutSideEmbedding Δ F hs hd (GlobalFactory.lift Δ F v) (lift_mem Δ F v) k := rfl

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
