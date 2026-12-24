import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPPhysicalCutLiftedPiece
import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCatalog

/-! The actual primitive waist lies in the intrinsic frontier of each
original adjacent piece after passing to the same coherent lift. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped UpperHalfPlane MatrixGroups Pointwise

variable {Γ : WP.V5.Local.Representation.SurfaceGroup} {a : PSLAxis Γ}

private theorem originalComponentRegion_disjoint {c d : CutComponent a} (h : c ≠ d) :
    Disjoint (componentRegion a c) (componentRegion a d) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hValue : y = x := Subtype.ext he
  rw [hValue] at hy
  exact h (hx.symm.trans hy)

/-- The certified opposite halfplanes imply distinct literal upstairs shores. -/
theorem actualWPPhysicalCut_left_ne_right (D : CutSides a) : D.left ≠ D.right := by
  intro he
  obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe D.left
  have hzLeft : z.val ∈ componentRegion a D.left := ⟨z, hz, rfl⟩
  have hzRight : z.val ∈ componentRegion a D.right := he ▸ hzLeft
  obtain ⟨x, hx, hX⟩ := D.leftSide hzLeft
  obtain ⟨y, hy, hY⟩ := D.rightSide hzRight
  have hxy : x = y := (isometry_smul ℍ D.normalization).injective (hX.trans hY.symm)
  change x.re < 0 at hx
  change 0 < y.re at hy
  rw [hxy] at hx
  exact (not_lt_of_ge hy.le) hx

variable (l : SL2Lift (Deck Γ)) [IsCancelSMul l.group ℍ]

local notation "F" => ({actualWPLiftedCutClass a l} : Finset (Classes.Primitive l.group))

private theorem originalWall_frontier_of_adjacentComponents
    {c d : CutComponent a} (hcd : c ≠ d) (z : CutPoint a)
    (hz : ConnectedComponents.mk z = c)
    (hC : axisWall a ⊆ frontier (componentRegion a c))
    (hD : axisWall a ⊆ frontier (componentRegion a d)) :
    axisWall a ⊆ frontier (FiniteCut.pieceDomain l.group F z.val) := by
  intro x hx
  have hComp : FiniteCut.cutComponent l.group F z.val = componentRegion a c :=
    (actualWPLiftedSingleton_component a l z).trans (congrArg (componentRegion a) hz)
  refine ⟨?_, ?_⟩
  · rw [FiniteCut.pieceDomain, closure_closure, hComp]
    exact (hC hx).1
  · intro hi
    obtain ⟨y, hyI, hyD⟩ :=
      (mem_closure_iff.mp (hD hx).1) _ isOpen_interior hi
    have hyOpen : y ∈ FiniteCut.cutOpen l.group F := by
      rw [actualWPLiftedSingleton_cutOpen]
      obtain ⟨u, _, rfl⟩ := hyD
      exact u.property
    have hzOpen : z.val ∈ FiniteCut.cutOpen l.group F := by
      rw [actualWPLiftedSingleton_cutOpen]
      exact z.property
    have hyC : y ∈ FiniteCut.pieceDomain l.group F z.val ∩ FiniteCut.cutOpen l.group F :=
      ⟨interior_subset hyI, hyOpen⟩
    rw [FiniteCut.pieceDomain_inter_cutOpen l.group F z.val hzOpen, hComp] at hyC
    exact (Set.disjoint_left.mp (originalComponentRegion_disjoint hcd)) hyC hyD

/-- The original axis itself is on the closed intrinsic left piece's boundary. -/
theorem actualWPPhysicalCut_leftPiece_frontier (D : CutSides a) (z : CutPoint a)
    (hz : ConnectedComponents.mk z = D.left) :
    axisWall a ⊆ frontier (FiniteCut.pieceDomain l.group F z.val) :=
  originalWall_frontier_of_adjacentComponents l (actualWPPhysicalCut_left_ne_right D)
    z hz D.leftFrontier D.rightFrontier

/-- The original axis itself is on the closed intrinsic right piece's boundary. -/
theorem actualWPPhysicalCut_rightPiece_frontier (D : CutSides a) (z : CutPoint a)
    (hz : ConnectedComponents.mk z = D.right) :
    axisWall a ⊆ frontier (FiniteCut.pieceDomain l.group F z.val) :=
  originalWall_frontier_of_adjacentComponents l (actualWPPhysicalCut_left_ne_right D).symm
    z hz D.rightFrontier D.leftFrontier

end WP.V5.GenuineChildCut
