import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ReplacementArcDeckReadout
import Papers.WP.Proof.Geometry.ActualCorePI1.SubgroupNaturality
import Papers.WP.Proof.Geometry.ActualFiniteCutComponents

/-! Two arcs carried by the same actual closed piece give a deck word
in the precise subgroup of that piece. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Function
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel

namespace WP.V5.BoundaryRelabelProposal

open ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.V5.Stage1.CorePI1 (subgroup_fundamentalGroupEquiv_natural)

private theorem replacementArcClass_map
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y : X} (a b : Path x y) :
    FundamentalGroup.map f y (replacementArcClass a b) =
      replacementArcClass (a.map f.continuous) (b.map f.continuous) := by
  simp only [replacementArcClass,←Path.Homotopic.Quotient.mk_symm,←Path.Homotopic.Quotient.mk_trans]
  change Path.Homotopic.Quotient.mk ((b.symm.trans a).map f.continuous) =
    Path.Homotopic.Quotient.mk ((b.map f.continuous).symm.trans (a.map f.continuous))
  rw [Path.map_trans,Path.map_symm]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- If both paths are on the literal subgroup orbit quotient, the
based difference lifts to precisely that original subgroup. -/
theorem replacement_arc_word_mem_subgroup (K : Subgroup SL(2, ℝ)) (hK : K ≤ Γ)
    {x y : ℍ} (a b : Path (OrbitSurface.projection K x) (OrbitSurface.projection K y)) :
    let i := SubgroupLoops.inclusion K Γ hK
    (replacementDeckReadout Γ y
      (replacementArcClass (a.map i.continuous) (b.map i.continuous))).val ∈ K := by
  let : DiscreteTopology K := SubgroupLoops.discrete_of_le K Γ hK
  let : IsCancelSMul K ℍ := SubgroupLoops.free_of_le K Γ hK
  let i := SubgroupLoops.inclusion K Γ hK
  let c := replacementArcClass a b
  have he : (Loops.fundamentalGroupEquiv Γ y
      (FundamentalGroup.map i (OrbitSurface.projection K y) c)).unop =
      Subgroup.inclusion hK (Loops.fundamentalGroupEquiv K y c).unop :=
    subgroup_fundamentalGroupEquiv_natural K Γ hK y c
  change (replacementDeckReadout Γ y
    (replacementArcClass (a.map i.continuous) (b.map i.continuous))).val ∈ K
  rw [← replacementArcClass_map]
  change (((Loops.fundamentalGroupEquiv Γ y
    (FundamentalGroup.map i (OrbitSurface.projection K y) c)).unop)⁻¹ : Γ).val ∈ K
  rw [he]
  exact K.inv_mem (Loops.fundamentalGroupEquiv K y c).unop.property

/-- In the actual convex cut piece, including its true physical cuff,
the ambient deck readout of the pair of arcs belongs to its real
component subgroup. -/
theorem replacement_arc_word_mem_actual_cut_piece
    (F : Finset (Classes.Primitive Γ)) (z : ℍ)
    (x y : pieceDomain Γ F z)
    (a b : Path (restrictedProjection (pieceGroup Γ F z) (pieceDomain Γ F z) x)
      (restrictedProjection (pieceGroup Γ F z) (pieceDomain Γ F z) y)) :
    let i := closedPieceAmbientMap_continuous Γ F z
    (replacementDeckReadout Γ y.val (replacementArcClass (a.map i) (b.map i))).val ∈
      pieceGroup Γ F z := by
  let K := pieceGroup Γ F z
  let hK := pieceGroup_le Γ F z
  have ha : a.map (closedPieceAmbientMap_continuous Γ F z) =
      (a.map continuous_subtype_val).map (SubgroupLoops.inclusion K Γ hK).continuous := by
    ext t
    rfl
  have hb : b.map (closedPieceAmbientMap_continuous Γ F z) =
      (b.map continuous_subtype_val).map (SubgroupLoops.inclusion K Γ hK).continuous := by
    ext t
    rfl
  dsimp only
  rw [ha,hb]
  exact replacement_arc_word_mem_subgroup Γ K hK (a.map continuous_subtype_val) (b.map continuous_subtype_val)

#print axioms replacement_arc_word_mem_actual_cut_piece

end WP.V5.BoundaryRelabelProposal
