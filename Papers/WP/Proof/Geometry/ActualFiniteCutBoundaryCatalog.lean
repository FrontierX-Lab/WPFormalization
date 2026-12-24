import Papers.WP.Proof.Geometry.ActualFiniteCutPeriodicBoundary
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge Axial ConvexDomain WP.Geometry.HyperbolicGaussBonnet

variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ]

/-- The sign uses the actual component base point and the original translated frame. -/
def cutLiftSide (z : ℍ) (c : Classes.Primitive Δ) (γ : Δ) : Bool :=
  decide (boundaryAxisAffine (liftFrame Δ c γ) (klein z) < 0)

/-- Equal recorded sides transport the actual selected open side, with the same c. -/
lemma cutLift_same_side_transport (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) (c : Classes.Primitive Δ) (hcF : c ∈ F) (γ δ : Δ)
    (hside : cutLiftSide Δ z c γ = cutLiftSide Δ z c δ)
    (u : ℍ) (hu : u ∈ cutComponent Δ F z) :
    centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c δ)) (klein z)
      (klein ((δ * γ⁻¹ : Δ) • u)) < 0 := by
  have he (y : ℍ) : (liftFrame Δ c δ)⁻¹ • ((δ * γ⁻¹ : Δ) • y) =
      (liftFrame Δ c γ)⁻¹ • y := by
    have hm : (liftFrame Δ c δ)⁻¹ * ((δ * γ⁻¹ : Δ) : SL(2, ℝ)) =
        (liftFrame Δ c γ)⁻¹ := by
      dsimp only [liftFrame]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    change (liftFrame Δ c δ)⁻¹ • (((δ * γ⁻¹ : Δ) : SL(2, ℝ)) • y) = _
    rw [← mul_smul, hm]
  have hn : boundaryAxisAffine (liftFrame Δ c δ) (klein ((δ * γ⁻¹ : Δ) • u)) < 0 ↔
      boundaryAxisAffine (liftFrame Δ c γ) (klein u) < 0 := by
    rw [boundaryAffine_neg_iff, boundaryAffine_neg_iff, he]
  have hp : 0 < boundaryAxisAffine (liftFrame Δ c δ) (klein ((δ * γ⁻¹ : Δ) • u)) ↔
      0 < boundaryAxisAffine (liftFrame Δ c γ) (klein u) := by
    rw [boundaryAffine_pos_iff, boundaryAffine_pos_iff, he]
  have hi : boundaryAxisAffine (liftFrame Δ c γ) (klein z) < 0 ↔
      boundaryAxisAffine (liftFrame Δ c δ) (klein z) < 0 := by
    exact decide_eq_decide.mp hside
  have hh := component_oriented_strict Δ F z hz c hcF γ u hu
  by_cases hγ : boundaryAxisAffine (liftFrame Δ c γ) (klein z) < 0
  · have hδ := hi.mp hγ
    simp only [centerOrientedAffine, hγ, hδ, ite_true] at hh ⊢
    exact hn.mpr hh
  · have hδ := not_iff_not.mpr hi |>.mp hγ
    simp only [centerOrientedAffine, hγ, hδ, ite_false, ContinuousAffineMap.neg_apply,
      neg_lt_zero] at hh ⊢
    exact hp.mpr hh

variable [DiscreteTopology Δ]

/-- Two boundary lifts of the same cut and same selected side are identified by an
actual element of Γ_U. This is the adjacency argument, not a catalog axiom. -/
theorem cutLift_same_side_mem_pieceStabilizer (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (c : Classes.Primitive Δ) (hcF : c ∈ F) (γ δ : Δ)
    (hγL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z))
    (hδL : axisLift Δ c δ ⊆ frontier (pieceDomain Δ F z))
    (hside : cutLiftSide Δ z c γ = cutLiftSide Δ z c δ) :
    δ * γ⁻¹ ∈ pieceStabilizer Δ F z := by
  let η := δ * γ⁻¹
  let P := liftFrame Δ c δ
  let x := conjugateAxis (liftFrame Δ c γ) 0
  let f := centerOrientedAffine (boundaryAxisAffine P) (klein z)
  have hxL : x ∈ axisLift Δ c γ := (axisLift_eq_normalized Δ c γ).symm ▸ mem_range_self 0
  have hηx : (η : SL(2, ℝ)) • x = conjugateAxis P 0 := by
    dsimp only [η, x, P, liftFrame, conjugateAxis]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]
  have hηxL : (η : SL(2, ℝ)) • x ∈ axisLift Δ c δ := by
    rw [hηx, axisLift_eq_normalized]
    exact mem_range_self 0
  obtain ⟨d, κ, r, hdF, hr, hηxQ, hgz, hg⟩ :=
    pieceDomain_full_halfplane_germ Δ F hs hd z hz _ (hδL hηxL)
  let Q := liftFrame Δ d κ
  let g := centerOrientedAffine (boundaryAxisAffine Q) (klein z)
  have heL : axisLift Δ c δ = axisLift Δ d κ := by
    by_contra hn
    exact Set.disjoint_left.mp
      (liftLines_pairwise_disjoint Δ F hs hd ⟨c, hcF, δ, rfl⟩ ⟨d, hdF, κ, rfl⟩ hn)
      hηxL ((axisLift_eq_normalized Δ d κ).symm ▸ hηxQ)
  have hn (y : ℍ) (hy : f (klein y) < 0) : g (klein y) ≠ 0 := by
    intro he
    have hyQ := (boundaryAxisAffine_zero_iff Q y).mp
      ((centerOrientedAffine_zero _ _ _).mp he)
    have hyP : y ∈ range (conjugateAxis P) := by
      rw [← axisLift_eq_normalized, heL, axisLift_eq_normalized]
      exact hyQ
    have hzero : f (klein y) = 0 := (centerOrientedAffine_zero _ _ _).mpr
      ((boundaryAxisAffine_zero_iff P y).mpr hyP)
    exact (ne_of_lt hy) hzero
  have hzside := component_oriented_strict Δ F z hz c hcF δ z (mem_cutComponent Δ F z hz)
  have hsign (y : ℍ) (hy : f (klein y) < 0) : g (klein y) < 0 := by
    have hh := same_strict_sign (affine_open_side_preconnected f) (fun w => g (klein w))
      (g.continuous.comp continuous_klein).continuousOn hn z y hzside hy
    rcases hh with ⟨hpos, _⟩ | ⟨_, hneg⟩
    · exact (hgz.not_gt hpos).elim
    · exact hneg
  have hxcl : x ∈ closure (cutComponent Δ F z) :=
    (pieceDomain_closed Δ F z).frontier_subset (hγL hxL)
  have hηcl : (η : SL(2, ℝ)) • x ∈
      closure ((fun y : ℍ => (η : SL(2, ℝ)) • y) '' cutComponent Δ F z) :=
    mem_closure_image (isometry_smul ℍ (η : SL(2, ℝ))).continuous.continuousAt hxcl
  let N := klein ⁻¹' ball (klein ((η : SL(2, ℝ)) • x)) r
  obtain ⟨v, hvN, u, hu, rfl⟩ := mem_closure_iff.mp hηcl N
    (isOpen_ball.preimage continuous_klein) (mem_ball_self hr)
  have hηside := cutLift_same_side_transport Δ F z hz c hcF γ δ hside u hu
  obtain ⟨w, hw, hew⟩ := (hg _ hvN).1.mpr (hsign _ hηside)
  apply mem_pieceStabilizer_of_point Δ F z η u hu
  change (η : SL(2, ℝ)) • u ∈ cutComponent Δ F z
  have hewu : w = (η : SL(2, ℝ)) • u := klein_injective hew
  rw [← hewu]
  exact hw

/-- Equal oriented cut sides have the same actual intrinsic boundary trace. -/
theorem cutLift_same_side_trace (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (c : Classes.Primitive Δ) (hcF : c ∈ F) (γ δ : Δ)
    (hγL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z))
    (hδL : axisLift Δ c δ ⊆ frontier (pieceDomain Δ F z))
    (hside : cutLiftSide Δ z c γ = cutLiftSide Δ z c δ) :
    boundaryLineTrace (pieceGroup Δ F z) (pieceDomain Δ F z)
      (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) (liftFrame Δ c γ) =
    boundaryLineTrace (pieceGroup Δ F z) (pieceDomain Δ F z)
      (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) (liftFrame Δ c δ) := by
  let Γ := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  let hi := pieceDomain_invariant Δ F z
  let hcl := pieceDomain_closed Δ F z
  let hgeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  let P := liftFrame Δ c γ
  let Q := liftFrame Δ c δ
  have hP : range (conjugateAxis P) ⊆ frontier C := by rwa [← axisLift_eq_normalized]
  have hQ : range (conjugateAxis Q) ⊆ frontier C := by rwa [← axisLift_eq_normalized]
  let η : Γ := ⟨(δ * γ⁻¹ : Δ), Subgroup.mem_map.mpr
    ⟨δ * γ⁻¹, cutLift_same_side_mem_pieceStabilizer Δ F hs hd z hz c hcF γ δ hγL hδL hside,
      rfl⟩⟩
  have he : (η : SL(2, ℝ)) * P = Q := by
    dsimp only [η, P, Q, liftFrame]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  let q := (boundaryComponentParam Γ C hi hcl Q hQ 0).val
  apply boundaryLineTrace_eq_of_meet Γ C hi hcl hgeo P Q hP hQ
  refine ⟨q, (boundaryLineTrace_mem_iff Γ C hi hcl P hP q).mpr ⟨0, ?_⟩,
    (boundaryComponentParam Γ C hi hcl Q hQ 0).property⟩
  change OrbitSurface.projection Γ (conjugateAxis P 0) =
    OrbitSurface.projection Γ (conjugateAxis Q 0)
  rw [← he]
  simpa only [conjugateAxis, mul_smul, Subgroup.smul_def] using
    (OrbitSurface.projection_smul Γ η (conjugateAxis P 0)).symm

/-- Indices are original cut lifts in the constructed frontier, not supplied circles. -/
def BoundaryCutLift (F : Finset (Classes.Primitive Δ)) (z : ℍ) :=
  {i : F × Δ // axisLift Δ i.1.val i.2 ⊆ frontier (pieceDomain Δ F z)}

/-- An actual point in the physical boundary on that exact indexed lift. -/
def boundaryCutLiftPoint (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (i : BoundaryCutLift Δ F z) : boundary (pieceGroup Δ F z) (pieceDomain Δ F z) :=
  boundaryProjection (pieceGroup Δ F z) (pieceDomain Δ F z)
    (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
    ⟨conjugateAxis (liftFrame Δ i.val.1.val i.val.2) 0,
      i.property ((axisLift_eq_normalized Δ i.val.1.val i.val.2).symm ▸ mem_range_self 0)⟩

def boundaryCutLiftComponent (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (i : BoundaryCutLift Δ F z) :
    ConnectedComponents (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)) :=
  ConnectedComponents.mk (boundaryCutLiftPoint Δ F z i)

omit [DiscreteTopology Δ] in
lemma boundaryCutLiftPoint_mem_trace (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (i : BoundaryCutLift Δ F z) : boundaryCutLiftPoint Δ F z i ∈
      boundaryLineTrace (pieceGroup Δ F z) (pieceDomain Δ F z)
        (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
          (liftFrame Δ i.val.1.val i.val.2) :=
  ⟨_, mem_range_self 0, rfl⟩

/-- Every actual physical boundary component is represented by one of the original lifts. -/
theorem boundaryCutLiftComponent_surjective (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) : Function.Surjective (boundaryCutLiftComponent Δ F z) := by
  intro k
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe k
  obtain ⟨w, hw⟩ := (boundaryProjection_openQuotient (pieceGroup Δ F z) (pieceDomain Δ F z)
    (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)).surjective q
  have hwcut := pieceDomain_frontier_subset_cut Δ F z hz w.property
  obtain ⟨L, hL⟩ := mem_iUnion.mp ((upstairsCut_eq_union Δ F).subset hwcut)
  obtain ⟨hLF, hwL⟩ := mem_iUnion.mp hL
  obtain ⟨c, hcF, γ, rfl⟩ := hLF
  let i : BoundaryCutLift Δ F z := ⟨(⟨c, hcF⟩, γ),
    cut_lift_whole_frontier Δ F hs hd z hz c hcF γ w.val hwL w.property⟩
  let P := liftFrame Δ c γ
  have hP : range (conjugateAxis P) ⊆ frontier (pieceDomain Δ F z) := by
    rw [← axisLift_eq_normalized]
    exact i.property
  have hqT : q ∈ boundaryLineTrace (pieceGroup Δ F z) (pieceDomain Δ F z)
      (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) P :=
    ⟨w, show w.val ∈ range (conjugateAxis P) from
      (axisLift_eq_normalized Δ c γ) ▸ hwL, hw⟩
  have hcomp := boundaryLineTrace_eq_component (pieceGroup Δ F z) (pieceDomain Δ F z)
    (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
    (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) P hP
    (boundaryCutLiftPoint Δ F z i) (boundaryCutLiftPoint_mem_trace Δ F z i)
  refine ⟨i, ?_⟩
  apply ConnectedComponents.coe_eq_coe.mpr
  have hq : q ∈ connectedComponent (boundaryCutLiftPoint Δ F z i) := hcomp ▸ hqT
  exact connectedComponent_eq hq

/-- The finite oriented index keeps both sides of the same ambient cut curve. -/
def boundaryCutLiftSignature (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (i : BoundaryCutLift Δ F z) : F × Bool :=
  (i.val.1, cutLiftSide Δ z i.val.1.val i.val.2)

/-- The signature determines the actual physical connected component. -/
theorem boundaryCutLiftComponent_eq_of_signature (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (i j : BoundaryCutLift Δ F z)
    (he : boundaryCutLiftSignature Δ F z i = boundaryCutLiftSignature Δ F z j) :
    boundaryCutLiftComponent Δ F z i = boundaryCutLiftComponent Δ F z j := by
  obtain ⟨⟨c, γ⟩, hi⟩ := i
  obtain ⟨⟨d, δ⟩, hj⟩ := j
  have hcd : c = d := congrArg Prod.fst he
  subst d
  have hside : cutLiftSide Δ z c.val γ = cutLiftSide Δ z c.val δ := congrArg Prod.snd he
  have htrace := cutLift_same_side_trace Δ F hs hd z hz c.val c.property γ δ hi hj hside
  let i : BoundaryCutLift Δ F z := ⟨(c, γ), hi⟩
  let j : BoundaryCutLift Δ F z := ⟨(c, δ), hj⟩
  have hP : range (conjugateAxis (liftFrame Δ c.val γ)) ⊆ frontier (pieceDomain Δ F z) := by
    rwa [← axisLift_eq_normalized]
  have hQ : range (conjugateAxis (liftFrame Δ c.val δ)) ⊆ frontier (pieceDomain Δ F z) := by
    rwa [← axisLift_eq_normalized]
  apply ConnectedComponents.coe_eq_coe.mpr
  rw [← boundaryLineTrace_eq_component (pieceGroup Δ F z) (pieceDomain Δ F z)
    (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
    (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) _ hP
    (boundaryCutLiftPoint Δ F z i) (boundaryCutLiftPoint_mem_trace Δ F z i),
    ← boundaryLineTrace_eq_component (pieceGroup Δ F z) (pieceDomain Δ F z)
    (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
    (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) _ hQ
    (boundaryCutLiftPoint Δ F z j) (boundaryCutLiftPoint_mem_trace Δ F z j)]
  exact htrace

section Catalog

variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- Choose only a proved original lift for each actual component; no circle is assumed. -/
def boundaryComponentLift
    (k : ConnectedComponents (boundary (pieceGroup Δ F z) (pieceDomain Δ F z))) :
    BoundaryCutLift Δ F z :=
  Classical.choose (boundaryCutLiftComponent_surjective Δ F hs hd z hz k)

lemma boundaryComponentLift_spec
    (k : ConnectedComponents (boundary (pieceGroup Δ F z) (pieceDomain Δ F z))) :
    boundaryCutLiftComponent Δ F z (boundaryComponentLift Δ F hs hd z hz k) = k :=
  Classical.choose_spec (boundaryCutLiftComponent_surjective Δ F hs hd z hz k)

/-- The finite oriented-side catalog is a proved embedding of actual physical components. -/
def finiteCutSideEmbedding :
    ConnectedComponents (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)) ↪ (F × Bool) where
  toFun k := boundaryCutLiftSignature Δ F z (boundaryComponentLift Δ F hs hd z hz k)
  inj' k l he := by
    rw [← boundaryComponentLift_spec Δ F hs hd z hz k,
      ← boundaryComponentLift_spec Δ F hs hd z hz l]
    exact boundaryCutLiftComponent_eq_of_signature Δ F hs hd z hz _ _ he

include hs hd hz in
/-- Finiteness of the true physical boundary components is derived from the original finite cut. -/
theorem finite_cut_boundary_components :
    Finite (ConnectedComponents (boundary (pieceGroup Δ F z) (pieceDomain Δ F z))) :=
  Finite.of_injective (finiteCutSideEmbedding Δ F hs hd z hz)
    (finiteCutSideEmbedding Δ F hs hd z hz).injective

include hs hd hz in
/-- Each original cut contributes at most its two intrinsic sides, not just one ambient trace. -/
theorem finite_cut_boundary_count_le :
    Nat.card (ConnectedComponents (boundary (pieceGroup Δ F z) (pieceDomain Δ F z))) ≤
      2 * F.card := by
  have he := Nat.card_le_card_of_injective (finiteCutSideEmbedding Δ F hs hd z hz)
    (finiteCutSideEmbedding Δ F hs hd z hz).injective
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe,
    Fintype.card_prod, Fintype.card_bool, Nat.mul_comm] using he

/-- The same catalog index, same actual component and same primitive-length circle are joint. -/
theorem finiteCutSideEmbedding_circle
    (k : ConnectedComponents (boundary (pieceGroup Δ F z) (pieceDomain Δ F z))) :
    ∃ i : BoundaryCutLift Δ F z,
      finiteCutSideEmbedding Δ F hs hd z hz k = boundaryCutLiftSignature Δ F z i ∧
      boundaryCutLiftComponent Δ F z i = k ∧
      ∃ e : AddCircle (Classes.length Δ i.val.1.val) ≃ₜ
          boundaryLineTrace (pieceGroup Δ F z) (pieceDomain Δ F z)
            (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
              (liftFrame Δ i.val.1.val i.val.2),
        ∀ t : ℝ, (e (t : AddCircle (Classes.length Δ i.val.1.val))).val.val.val =
          OrbitSurface.projection (pieceGroup Δ F z) (cutLiftAxis Δ i.val.1.val i.val.2 t) := by
  let i := boundaryComponentLift Δ F hs hd z hz k
  refine ⟨i, rfl, boundaryComponentLift_spec Δ F hs hd z hz k, ?_⟩
  exact cutLift_boundary_circle_homeomorph Δ F hs hd z hz i.val.1.val i.val.1.property
    i.val.2 i.property

end Catalog

/-- The empty cut has empty physical boundary, without choosing any primitive witness. -/
theorem finite_cut_empty_boundary (z : ℍ) :
    IsEmpty (boundary (pieceGroup Δ ∅ z) (pieceDomain Δ ∅ z)) := by
  have hz : z ∈ cutOpen Δ ∅ := by simp [cutOpen, upstairsCut, cutTrace]
  refine ⟨fun q => ?_⟩
  obtain ⟨i, _⟩ := boundaryCutLiftComponent_surjective Δ ∅ (by simp) (by simp) z hz
    (ConnectedComponents.mk q)
  exact Finset.notMem_empty _ i.val.1.property

end WP.Geometry.HyperbolicModel.FiniteCut
