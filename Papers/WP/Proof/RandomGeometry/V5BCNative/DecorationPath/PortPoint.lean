import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.Chain
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPorts.BlackMate

/-! A chosen black port's physical midpoint is determined by the FINITE
patch alone. Its actual child realizes the very same quotient point. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.DecorationPath
open Common VertexRoot CyclicReroot ComponentPorts
open WP.V5.Brownian.BC.Geometry

/-- Choice from the already PROVED actual leaf-mate incidence; depends only
on the discrete patch, not its angles, the mark or attached children. -/
def portInterior (p : PatchShape) (hp : 0<associatedCount p) (j : BlackPort p) : InteriorIndex p :=
  Classical.choose (black_leafMate_interior p hp j)

lemma portInterior_spec (p : PatchShape) (hp : 0<associatedCount p) (j : BlackPort p) :
    interiorEmbedding p (portInterior p hp j)=(leafMate p.shape j.val).1 :=
  Classical.choose_spec (black_leafMate_interior p hp j)

def portSide (p : PatchShape) (j : BlackPort p) : Fin 3 := (leafMate p.shape j.val).2

def portTrianglePoint (p : PatchShape) (x : Coordinates p.shape)
    (hp : 0<associatedCount p) (j : BlackPort p) : Triangle :=
  triangleSide (portSide p j)
    (vertexCentre (.inl ⟨p.shape,x⟩) (interiorGeometricVertex p x (portInterior p hp j)) (portSide p j))

def portPatchPoint (g : GraftedData) (hp : 0<associatedCount g.patch)
    (j : BlackPort g.patch) : GraftRawPoint g :=
  (Sum.inl (portInterior g.patch hp j),portTrianglePoint g.patch g.angles hp j)

def portChildPoint (g : GraftedData) (j : BlackPort g.patch) : GraftRawPoint g :=
  (Sum.inr ⟨j,firstChildVertex g j⟩,
    triangleSide 0 (vertexCentre (g.children j) (firstChildVertex g j).val 0))

lemma portInterior_paired (g : GraftedData) (hp : 0<associatedCount g.patch)
    (j : BlackPort g.patch) :
    Paired (patchCode g) (patchVertex g (portInterior g.patch hp j)) (portSide g.patch j)
      (blackStub g j) 0 := by
  let F : FiniteTree := ⟨g.patch.shape,g.angles⟩
  have hi : patchVertex g (portInterior g.patch hp j)=
      vertexIndexEquiv F (leafMate g.patch.shape j.val).1 := by
    change vertexIndexEquiv F (interiorEmbedding g.patch (portInterior g.patch hp j))=_
    rw [portInterior_spec]
  have hb : blackStub g j=actualLeafVertex F j.val := by
    unfold blackStub actualLeafVertex
    rw [vertexPartition_leaf]
  rw [hi,hb]
  exact actual_leafMate_paired F j.val

lemma port_midpoints_graftPair (g : GraftedData) (hp : 0<associatedCount g.patch)
    (j : BlackPort g.patch) : graftPair g (portPatchPoint g hp j) (portChildPoint g j) := by
  refine ⟨j,portInterior g.patch hp j,portSide g.patch j,
    vertexCentre (patchCode g) (patchVertex g (portInterior g.patch hp j)) (portSide g.patch j),
    portInterior_paired g hp j,rfl,?_⟩
  unfold portChildPoint
  congr 2
  ring

/-- The child may be FINITE or INFINITE: no child regularity/law enters the
explicit patch midpoint. Normal regularity is only for the fixed metric. -/
lemma port_midpoints_same_projection (g : GraftedData) (hp : 0<associatedCount g.patch)
    (j : BlackPort g.patch) (R : GraftMetricRegularity g) :
    graftProjection g R (portPatchPoint g hp j)=graftProjection g R (portChildPoint g j) :=
  projection_eq_of_glue g R _ _ (Or.inl (Or.inr (Or.inr (port_midpoints_graftPair g hp j))))

end WP.V5.Brownian.BC.DecorationPath
