import Papers.WP.Proof.Geometry.ActualCompactConvexDiskAttachmentLift

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval _root_.Topology CategoryTheory

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Topology

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)

lemma nativeFaceArc_not_vertex (j : TrueFace f) (t : I)
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1) :
    nativeFaceArc Γ C o f hcompact hmodel j t ∉ fundamentalVertices Γ C o f := by
  rw [mem_fundamentalVertices]
  exact fun h => (faceOpen_avoids_extremes f hcompact j).le_bot
    ⟨nativeFaceArc_open Γ C o f hcompact hmodel j t ht, h⟩

lemma upstairsNativeArc_fibers (i j : TrueFace f) (s t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (he : nativeFaceArc Γ C o f hcompact hmodel i s =
      nativeFaceArc Γ C o f hcompact hmodel j t) : i = j ∧ s = t := by
  have hn := nativeFaceArc_not_vertex Γ C o f hcompact hmodel j t ⟨ht0, ht1⟩
  have hs0 : s ≠ 0 := by
    intro h
    exact hn (he ▸ (h ▸ (nativeFaceArc_endpoints Γ C o f hcompact hmodel i).1))
  have hs1 : s ≠ 1 := by
    intro h
    exact hn (he ▸ (h ▸ (nativeFaceArc_endpoints Γ C o f hcompact hmodel i).2))
  have hs : 0 < (s : ℝ) ∧ (s : ℝ) < 1 :=
    ⟨lt_of_le_of_ne s.property.1 (fun h => hs0 (Subtype.ext h.symm)),
      lt_of_le_of_ne s.property.2 (fun h => hs1 (Subtype.ext h))⟩
  have hij : i = j := by
    by_contra h
    apply (faceOpen_disjoint f hcompact i j h).le_bot
    refine ⟨nativeFaceArc_open Γ C o f hcompact hmodel i s hs, ?_⟩
    rw [he]
    exact nativeFaceArc_open Γ C o f hcompact hmodel j t ⟨ht0, ht1⟩
  subst j
  exact ⟨rfl, nativeFaceArc_injective Γ C o f hcompact hmodel i he⟩

/-- The complete actual upstairs frontier, with no duplicate or point-contact edges. -/
def upstairsFrontierGraph : RationalNativeGraph.Data (fundamentalDomain Γ C o)
    (fundamentalVertices Γ C o f) (TrueFace f) where
  carrier := {z | klein z ∈ frontier (affineRegion f)}
  vertex := Subtype.val
  arc := nativeFaceArc Γ C o f hcompact hmodel
  vertex_injective := Subtype.val_injective
  arc_continuous := nativeFaceArc_continuous Γ C o f hcompact hmodel
  endpoints := by
    intro j
    exact ⟨⟨⟨_, (nativeFaceArc_endpoints Γ C o f hcompact hmodel j).1⟩, rfl⟩,
      ⟨⟨_, (nativeFaceArc_endpoints Γ C o f hcompact hmodel j).2⟩, rfl⟩⟩
  fibers := upstairsNativeArc_fibers Γ C o f hcompact hmodel
  avoids := by
    rintro j t ht0 ht1 ⟨v, hv⟩
    exact nativeFaceArc_not_vertex Γ C o f hcompact hmodel j t ⟨ht0, ht1⟩
      (hv ▸ v.property)
  cover := by
    ext z
    constructor
    · rintro (⟨v, rfl⟩ | hz)
      · rw [true_faces_frontier_cover f hcompact]
        exact Or.inl ((mem_fundamentalVertices Γ C o f v).mp v.property)
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hz
        exact face_subset_frontier f j (nativeFaceArc_mem Γ C o f hcompact hmodel j t)
    · intro hz
      rw [true_faces_frontier_cover f hcompact] at hz
      rcases hz with hz | hz
      · exact Or.inl ⟨⟨z, (mem_fundamentalVertices Γ C o f z).mpr hz⟩, rfl⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hz
        exact Or.inr (mem_iUnion.mpr ⟨j,
          (nativeFaceArc_range Γ C o f hcompact hmodel j).symm ▸
            faceOpen_subset f hcompact j hj⟩)

lemma upstairsFrontierGraph_carrier (z : fundamentalDomain Γ C o) :
    z ∈ (upstairsFrontierGraph Γ C o f hcompact hmodel).carrier ↔
      z.val ∈ frontier (fundamentalDomain Γ C o) := by
  change klein z ∈ frontier (affineRegion f) ↔ _
  rw [← hmodel]
  exact Set.ext_iff.mp (preimage_frontier_klein_image (fundamentalDomain Γ C o)) z.val

/-- The retained disk homeomorphism restricts to this exact native frontier graph. -/
def sphereFrontierHomeomorph
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
    (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1) :
    RationalSingleDisk.Sphere ≃ₜ
      (upstairsFrontierGraph Γ C o f hcompact hmodel).carrier where
  toFun x := ⟨e ⟨x.val, sphere_subset_closedBall x.property⟩,
    (upstairsFrontierGraph_carrier Γ C o f hcompact hmodel _).mpr ((hF _).mpr x.property)⟩
  invFun z := ⟨(e.symm z.val).val, (hF _).mp (by
    simpa only [e.apply_symm_apply] using
      (upstairsFrontierGraph_carrier Γ C o f hcompact hmodel z.val).mp z.property)⟩
  left_inv x := by
    apply Subtype.ext
    exact congrArg (fun y : closedBall (0 : Fin 2 → ℝ) 1 => y.val) (e.symm_apply_apply
      ⟨x.val, sphere_subset_closedBall x.property⟩)
  right_inv z := Subtype.ext (e.apply_symm_apply z.val)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hInv : Invariant Γ C) (hc : IsClosed C)

/-- Literal qK restricted to the complete upstairs frontier and original B₁. -/
def frontierProjection : C((upstairsFrontierGraph Γ C o f hcompact hmodel).carrier,
    (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel).carrier) :=
  ⟨fun z => ⟨fundamentalProjection Γ C o z.val,
    ⟨z.val, (upstairsFrontierGraph_carrier Γ C o f hcompact hmodel z.val).mp z.property,
      rfl⟩⟩,
    ((continuous_fundamentalProjection Γ C o).comp continuous_subtype_val).subtype_mk _⟩

/-- An equality of the original continuous maps, not only of point sets or homology ranks. -/
lemma attachingBoundary_frontierProjection
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
    (hI : ∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1)
    (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1) :
    RationalSingleDisk.attachingBoundary
      (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
      (liftedAttachment Γ C o hInv hc e hI hF) =
      (frontierProjection Γ C o f hcompact hmodel hInv hc).comp
        ⟨sphereFrontierHomeomorph Γ C o f hcompact hmodel e hF,
          (sphereFrontierHomeomorph Γ C o f hcompact hmodel e hF).continuous⟩ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact characteristicFromDisk_value Γ C o e ⟨x.val, sphere_subset_closedBall x.property⟩

/-- Exact factorization on the native singular H₁ maps, before any edge-degree computation. -/
lemma attaching_homology_frontierProjection
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
    (hI : ∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1)
    (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1) :
    RationalHomology.map (RationalSingleDisk.attachingBoundary
      (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
      (liftedAttachment Γ C o hInv hc e hI hF)) 1 =
    (RationalHomology.homotopyEquivIso
      (sphereFrontierHomeomorph Γ C o f hcompact hmodel e hF).toHomotopyEquiv 1).hom ≫
      RationalHomology.map (frontierProjection Γ C o f hcompact hmodel hInv hc) 1 := by
  rw [attachingBoundary_frontierProjection, RationalHomology.map_comp]
  rfl

/-- The actual frontier graph has the old sphere-H₁ coordinate; no positive basis is asserted. -/
def frontierH1Coordinates
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
    (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1) :
    RationalHomology.group (upstairsFrontierGraph Γ C o f hcompact hmodel).carrier 1 ≅
      RationalHomology.coefficient :=
  RationalHomology.homotopyEquivIso
    (sphereFrontierHomeomorph Γ C o f hcompact hmodel e hF).symm.toHomotopyEquiv 1 ≪≫
      RationalSingleDisk.sphereH1Coordinates

end WP.Geometry.HyperbolicModel.ConvexDomain
