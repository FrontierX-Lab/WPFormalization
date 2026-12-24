import Papers.WP.Proof.RandomGeometry.V5BCNative.CanonicalGraftAtlas.Charts

/-! All four original graftPaired constructors are matched, retaining the
full real children, actual patch sides and both attachment directions. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.CanonicalGraftAtlas
open WP.V5.Local Common VertexRoot RootForestEdges RootForestGeometry
open WP.V5.Brownian.BC.Geometry GraftRealizationProposal SideDevelopment

theorem baseChart_match (g : GraftedData) (v w : GraftVertex g)
    (j k : Fin 3) (t : ℝ) (h : graftPaired g v j w k) :
    baseChart g v • sidePoint j t = baseChart g w • sidePoint k
      (graftCentre g v j+graftCentre g w k-t) := by
  rcases h with ⟨i,l,rfl,rfl,hp⟩ | ⟨p,a,b,rfl,rfl,hp⟩ |
    ⟨p,i,rfl,rfl,hk,hp⟩ | ⟨p,i,rfl,rfl,hj,hp⟩
  · exact codeAtlas_paired_match (canonicalCodeAtlas (VertexRoot.patchCode g))
      (patchVertex g i) (patchVertex g l) j k t hp
  · change ((canonicalCodeAtlas (VertexRoot.patchCode g)).chart (blackStub g p)*
        developingStep 0 0 0*(canonicalCodeAtlas (g.children p)).chart a.val) • sidePoint j t =
      ((canonicalCodeAtlas (VertexRoot.patchCode g)).chart (blackStub g p)*
        developingStep 0 0 0*(canonicalCodeAtlas (g.children p)).chart b.val) • sidePoint k
      (vertexCentre (g.children p) a.val j+vertexCentre (g.children p) b.val k-t)
    simp only [mul_smul]
    rw [codeAtlas_paired_match (canonicalCodeAtlas (g.children p)) a.val b.val j k t hp]
  · subst k
    exact base_attachment_match g p i j t hp
  · subst j
    have he := base_attachment_match g p i k
      (graftCentre g (Sum.inr ⟨p,firstChildVertex g p⟩) 0+graftCentre g (Sum.inl i) k-t) hp
    have ht : graftCentre g (Sum.inl i) k+graftCentre g (Sum.inr ⟨p,firstChildVertex g p⟩) 0-
        (graftCentre g (Sum.inr ⟨p,firstChildVertex g p⟩) 0+graftCentre g (Sum.inl i) k-t)=t := by ring
    rw [ht] at he
    exact he.symm

theorem normalizedChart_match (g : GraftedData) (v w : GraftVertex g)
    (j k : Fin 3) (t : ℝ) (h : graftPaired g v j w k) :
    normalizedChart g v • sidePoint j t = normalizedChart g w • sidePoint k
      (graftCentre g v j+graftCentre g w k-t) := by
  simp only [normalizedChart,mul_smul]
  rw [baseChart_match g v w j k t h]

end WP.V5.Brownian.BC.CanonicalGraftAtlas
