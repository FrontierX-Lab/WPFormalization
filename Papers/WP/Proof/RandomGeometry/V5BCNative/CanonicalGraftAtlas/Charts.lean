import Papers.WP.Proof.RandomGeometry.V5BCNative.CanonicalGraftAtlas.CodeAtlas
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftAtlasUnique.Unique

/-! A deterministic candidate chart for the SAME complete graft. The extra
zero-centre half-turn is required when BOTH artificial leaf pieces disappear. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.CanonicalGraftAtlas
open WP.V5.Local Common VertexRoot RootForestEdges RootForestGeometry CyclicReroot
open WP.V5.Brownian.BC.Geometry GraftRealizationProposal SideDevelopment

def baseChart (g : GraftedData) : GraftVertex g → PSL2 :=
  Sum.elim
    (fun i => (canonicalCodeAtlas (VertexRoot.patchCode g)).chart (patchVertex g i))
    (fun q => (canonicalCodeAtlas (VertexRoot.patchCode g)).chart (blackStub g q.1) *
      developingStep 0 0 0 * (canonicalCodeAtlas (g.children q.1)).chart q.2.val)

def normalizedChart (g : GraftedData) (v : GraftVertex g) : PSL2 :=
  (baseChart g (Sum.inl g.mark.1))⁻¹ * baseChart g v

theorem normalizedChart_root (g : GraftedData) : normalizedChart g (Sum.inl g.mark.1)=1 :=
  inv_mul_cancel _

theorem blackStub_centre_zero (g : GraftedData) (p : BlackPort g.patch) :
    vertexCentre (VertexRoot.patchCode g) (blackStub g p) 0=0 := by
  have h : vertexAngles (VertexRoot.patchCode g) (blackStub g p)=none :=
    actual_vertexAngles_leaf ⟨g.patch.shape,g.angles⟩ p.val
  unfold vertexCentre
  rw [h]

theorem base_attachment_match (g : GraftedData) (p : BlackPort g.patch)
    (i : InteriorIndex g.patch) (j : Fin 3) (s : ℝ)
    (hp : Paired (VertexRoot.patchCode g) (patchVertex g i) j (blackStub g p) 0) :
    baseChart g (Sum.inl i) • sidePoint j s =
      baseChart g (Sum.inr ⟨p,firstChildVertex g p⟩) • sidePoint 0
        (graftCentre g (Sum.inl i) j+graftCentre g (Sum.inr ⟨p,firstChildVertex g p⟩) 0-s) := by
  let A := canonicalCodeAtlas (VertexRoot.patchCode g)
  let B := canonicalCodeAtlas (g.children p)
  have hA := codeAtlas_paired_match A (patchVertex g i) (blackStub g p) j 0 s hp
  rw [blackStub_centre_zero,add_zero] at hA
  have ha : AdjacentSides (g.children p) (rootVertex (g.children p)) 0
      (firstChildVertex g p).val 0 := ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
  have hB := B.edge_match _ _ 0 0 (s-vertexCentre (VertexRoot.patchCode g) (patchVertex g i) j) ha
  rw [B.root_chart,one_smul] at hB
  change sidePoint 0 (s-vertexCentre (VertexRoot.patchCode g) (patchVertex g i) j) =
    B.chart (firstChildVertex g p).val • sidePoint 0
      (0+vertexCentre (g.children p) (firstChildVertex g p).val 0-
        (s-vertexCentre (VertexRoot.patchCode g) (patchVertex g i) j)) at hB
  have ht : 0+vertexCentre (g.children p) (firstChildVertex g p).val 0-
      (s-vertexCentre (VertexRoot.patchCode g) (patchVertex g i) j)=
      vertexCentre (VertexRoot.patchCode g) (patchVertex g i) j+
        vertexCentre (g.children p) (firstChildVertex g p).val 0-s := by ring
  rw [ht] at hB
  change A.chart (patchVertex g i) • sidePoint j s =
    (A.chart (blackStub g p)*developingStep 0 0 0*B.chart (firstChildVertex g p).val) •
      sidePoint 0 (vertexCentre (VertexRoot.patchCode g) (patchVertex g i) j+
        vertexCentre (g.children p) (firstChildVertex g p).val 0-s)
  rw [mul_smul,mul_smul,←hB,zeroStep_smul]
  have hn : -(s-vertexCentre (VertexRoot.patchCode g) (patchVertex g i) j)=
      vertexCentre (VertexRoot.patchCode g) (patchVertex g i) j-s := by ring
  rw [hn]
  exact hA

end WP.V5.Brownian.BC.CanonicalGraftAtlas
