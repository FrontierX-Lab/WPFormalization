import Papers.WP.Proof.Geometry.Node.NodeDenseOpenRestriction
import Papers.WP.Proof.Geometry.Node.ScalarFibreRelativeDimension
import Mathlib.AlgebraicGeometry.Morphisms.Etale

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace WP.Geometry.Prestable

variable (L : Type) [Field L]

/-- The genuine affine plane node with its original polynomial ground map. -/
abbrev NodeModel := Spec (CommRingCat.of (NodeAlgebra.CoordinateRing L))

def nodeGround : NodeModel L ⟶ Spec (CommRingCat.of L) :=
  Spec.map (CommRingCat.ofHom (algebraMap L (NodeAlgebra.CoordinateRing L)))

abbrev nodeOrigin : NodeModel L := NodeBranchFinite.nodeOrigin L

variable {L} {X Y : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of L))

/-- A point lies in a genuine open neighbourhood smooth of relative dimension one. -/
def SmoothAt (x : X) : Prop :=
  ∃ (U : Scheme.{0}) (j : U ⟶ X) (_ : IsOpenImmersion j) (u : U),
    j u = x ∧ SmoothOfRelativeDimension 1 (j ≫ q)

/-- A COMMON etale neighbourhood of the curve point and the actual node ORIGIN.
The entire ground square, both etale maps, and both point equations are retained. -/
structure NodeNeighbourhood (x : X) where
  U : Scheme.{0}
  toCurve : U ⟶ X
  toNode : U ⟶ NodeModel L
  [curveEtale : Etale toCurve]
  [nodeEtale : Etale toNode]
  point : U
  curve_point : toCurve point = x
  origin_point : toNode point = nodeOrigin L
  ground_square : toCurve ≫ q = toNode ≫ nodeGround L

/-- The usual smooth-or-etale-node local condition; no reference to a conic family. -/
def AtWorstNodal : Prop := ∀ x : X, SmoothAt q x ∨ Nonempty (NodeNeighbourhood q x)

theorem smoothAt_of_smooth [SmoothOfRelativeDimension 1 q] (x : X) : SmoothAt q x := by
  refine ⟨X, 𝟙 X, inferInstance, x, ?_, ?_⟩
  · simp
  · simpa using (inferInstanceAs (SmoothOfRelativeDimension 1 q))

theorem atWorstNodal_of_smooth [SmoothOfRelativeDimension 1 q] : AtWorstNodal q :=
  fun x => Or.inl (smoothAt_of_smooth q x)

variable {q} (e : X ≅ Y) (r : Y ⟶ Spec (CommRingCat.of L))
    (he : e.hom ≫ r = q)

def NodeNeighbourhood.transport {x : X} (c : NodeNeighbourhood q x) :
    NodeNeighbourhood r (e.hom x) where
  U := c.U
  toCurve := c.toCurve ≫ e.hom
  toNode := c.toNode
  curveEtale := by have := c.curveEtale; infer_instance
  nodeEtale := c.nodeEtale
  point := c.point
  curve_point := by simpa only [Scheme.Hom.comp_apply] using congrArg e.hom c.curve_point
  origin_point := c.origin_point
  ground_square := by rw [Category.assoc, he]; exact c.ground_square

include he in
theorem smoothAt_transport {x : X} (h : SmoothAt q x) : SmoothAt r (e.hom x) := by
  obtain ⟨U, j, hj, u, hu, hs⟩ := h
  refine ⟨U, j ≫ e.hom, ?_, u, ?_, ?_⟩
  · have := hj; infer_instance
  · simpa only [Scheme.Hom.comp_apply] using congrArg e.hom hu
  · rw [Category.assoc, he]; exact hs

include he in
theorem atWorstNodal_transport (h : AtWorstNodal q) : AtWorstNodal r := by
  intro y
  have hxy : e.hom (e.inv y) = y := by
    change (e.inv ≫ e.hom) y = y
    rw [Iso.inv_hom_id]
    rfl
  rcases h (e.inv y) with hs | hn
  · left
    exact hxy ▸ smoothAt_transport e r he hs
  · right
    obtain ⟨c⟩ := hn
    exact ⟨hxy ▸ NodeNeighbourhood.transport e r he c⟩

variable (L)

/-- The standard node has a genuine chart at its actual unique candidate node. -/
def modelOriginNeighbourhood : NodeNeighbourhood (nodeGround L) (nodeOrigin L) where
  U := NodeModel L
  toCurve := 𝟙 _
  toNode := 𝟙 _
  point := nodeOrigin L
  curve_point := by simp
  origin_point := by simp
  ground_square := rfl

/-- The actual product affine scheme is smooth over the ground field in dimension one. -/
theorem branchGround_smooth : SmoothOfRelativeDimension 1
    (Spec.map (CommRingCat.ofHom (algebraMap L (NodeBranchFinite.BranchProduct L)))) := by
  let f : Spec (CommRingCat.of (NodeBranchFinite.BranchProduct L)) ⟶
      Spec (CommRingCat.of L) := Spec.map (CommRingCat.ofHom (algebraMap L _))
  let j : Bool → (Spec (CommRingCat.of (Polynomial L)) ⟶
      Spec (CommRingCat.of (NodeBranchFinite.BranchProduct L))) :=
    fun b => if b then NodeBranchFinite.rightBranchMorphism L else
      NodeBranchFinite.leftBranchMorphism L
  have hj (b : Bool) : IsOpenImmersion (j b) := by
    cases b
    · exact NodeNormalization.leftBranch_openImmersion L
    · exact NodeNormalization.rightBranch_openImmersion L
  let cover : (Spec (CommRingCat.of (NodeBranchFinite.BranchProduct L))).OpenCover :=
    Scheme.Cover.mkOfCovers Bool (fun _ => Spec (CommRingCat.of (Polynomial L))) j
      (fun x => by
        rcases NodeNormalization.branch_spectrum_cover L x with ⟨y, hy⟩ | ⟨y, hy⟩
        · exact ⟨false, y, hy⟩
        · exact ⟨true, y, hy⟩) hj
  let : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 1)
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  apply (IsZariskiLocalAtSource.iff_of_openCover
    (P := @SmoothOfRelativeDimension 1) (f := f) (𝒰 := cover)).mpr
  intro b
  change Bool at b
  change SmoothOfRelativeDimension 1 (j b ≫ f)
  have hground : j b ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap L (Polynomial L))) := by
    cases b <;>
      dsimp [j, f, NodeBranchFinite.leftBranchMorphism, NodeBranchFinite.rightBranchMorphism] <;>
      rw [← Spec.map_comp] <;> rfl
  rw [hground]
  exact ScalarFibreGeometry.polynomialGround_relativeDimension_one L

/-- The literal original branch map commutes with the actual polynomial ground maps. -/
theorem branch_ground : NodeBranchFinite.branchMorphism L ≫ nodeGround L =
    Spec.map (CommRingCat.ofHom (algebraMap L (NodeBranchFinite.BranchProduct L))) := by
  rw [NodeBranchFinite.branchMorphism, nodeGround, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact (NodeBranchFinite.branchInclusion L).commutes

def nodePuncture : (NodeModel L).Opens :=
  PrimeSpectrum.basicOpen (NodeAlgebra.xClass L + NodeAlgebra.yClass L)

/-- The actual complement of the one origin is smooth, through the true restriction iso. -/
theorem nodePuncture_smooth : SmoothOfRelativeDimension 1
    ((nodePuncture L).ι ≫ nodeGround L) := by
  let U : (NodeModel L).Opens :=
    PrimeSpectrum.basicOpen (NodeAlgebra.xClass L + NodeAlgebra.yClass L)
  let ν := NodeBranchFinite.branchMorphism L
  have hν : IsIso (ν ∣_ U) := NodeNormalization.branchMorphism_restrict_separator_isIso L
  have hs := HasRingHomProperty.comp_of_isOpenImmersion
    (P := @SmoothOfRelativeDimension 1) (ν ⁻¹ᵁ U).ι
      (Spec.map (CommRingCat.ofHom (algebraMap L (NodeBranchFinite.BranchProduct L))))
      (branchGround_smooth L)
  apply (MorphismProperty.cancel_left_of_respectsIso
    (@SmoothOfRelativeDimension 1) (ν ∣_ U) (U.ι ≫ nodeGround L)).mp
  rw [← Category.assoc, morphismRestrict_ι, Category.assoc, branch_ground]
  exact hs

/-- This statement retains the unique origin explicitly, without classifying a curve by its name. -/
theorem node_smooth_away_origin (x : NodeModel L) (hx : x ≠ nodeOrigin L) :
    SmoothAt (nodeGround L) x := by
  have hxU : x ∈ nodePuncture L := by
    change x ∈ (PrimeSpectrum.basicOpen (NodeAlgebra.xClass L + NodeAlgebra.yClass L) :
      Set (PrimeSpectrum (NodeAlgebra.CoordinateRing L)))
    rw [NodeNormalization.separator_basicOpen_eq_compl_origin L]
    exact hx
  exact ⟨(nodePuncture L).toScheme, (nodePuncture L).ι,
    inferInstance, ⟨x, hxU⟩, rfl, nodePuncture_smooth L⟩

theorem node_atWorstNodal : AtWorstNodal (nodeGround L) := by
  intro x
  by_cases hx : x = nodeOrigin L
  · subst x
    exact Or.inr ⟨modelOriginNeighbourhood L⟩
  · exact Or.inl (node_smooth_away_origin L x hx)

end WP.Geometry.Prestable
