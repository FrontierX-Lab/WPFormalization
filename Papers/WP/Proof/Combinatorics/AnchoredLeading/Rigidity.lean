import Papers.WP.Proof.Critical.CutSkeletonDegree

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.AnchoredLeading
open WP.External WP.Critical

/-- Original connected incidence, edge labels individually preserved up to
endpoint flips, and one fixed vertex force EVERY original vertex fixed.
Loops are allowed; this assertion deliberately does not claim flips false. -/
theorem edgewise_vertex_fixed {n r : ℕ} (D : MulticurveCutData n r)
    (hc : D.ConnectedWithin Finset.univ) (v : Fin D.components ≃ Fin D.components)
    (b : Fin r → Bool)
    (hedge : ∀ e j, v (D.edgeVertex (e,j))=D.edgeVertex (e,if b e then j.rev else j))
    (root : Fin D.components) (hroot : v root=root) : ∀ c, v c=c := by
  have hstep {a c : Fin D.components} (h : D.AdjacentWithin Finset.univ a c) (ha : v a=a) : v c=c := by
    obtain ⟨_,_,e,⟨h0,h1⟩|⟨h1,h0⟩⟩ := h
    · have he0 := hedge e 0
      have he1 := hedge e 1
      cases hbe : b e
      · simpa [hbe,h0,h1] using he1
      · have hac : a=c := by simpa [hbe,h0,h1,ha] using he0
        simpa only [←hac] using ha
    · have he0 := hedge e 0
      have he1 := hedge e 1
      cases hbe : b e
      · simpa [hbe,h0,h1] using he0
      · have hac : a=c := by simpa [hbe,h0,h1,ha] using he1
        simpa only [←hac] using ha
  intro c
  have hp := hc.2 root (Finset.mem_univ _) c (Finset.mem_univ _)
  induction hp with
  | refl => exact hroot
  | tail hp hadj ih => exact hstep hadj ih

/-- A unique positive-genus root fixes the source vertex names under an
actual isomorphism between cuts of the same individually edge-labelled S. -/
theorem unique_genus_root_vertices_fixed {r q n g : ℕ} (S : CutSkeleton r q)
    (hS : S.Connected) (a : Fin q → ℕ) (root : Fin q) (hg : 1≤g)
    (hroot : a root=g) (hz : ∀ c, c≠root → a c=0)
    (sigma tau : Fin n → Fin q) (I : (S.cutData a sigma).Isomorphism (S.cutData a tau)) :
    ∀ c, I.vertexEquiv c=c := by
  have hfix : I.vertexEquiv root=root := by
    by_contra hn
    have hzero := hz (I.vertexEquiv root) hn
    have hgen := I.genus_eq root
    change a (I.vertexEquiv root)=a root at hgen
    rw [hzero,hroot] at hgen
    omega
  have hc : (S.cutData a sigma).ConnectedWithin Finset.univ := hS
  exact edgewise_vertex_fixed (S.cutData a sigma) hc I.vertexEquiv I.flip I.edge_eq root hfix

/-- Hence the original individually labelled cusp map is unique; no orbit
cardinality, class identification or desired normalization is a hypothesis. -/
theorem unique_genus_root_cusps_eq {r q n g : ℕ} (S : CutSkeleton r q)
    (hS : S.Connected) (a : Fin q → ℕ) (root : Fin q) (hg : 1≤g)
    (hroot : a root=g) (hz : ∀ c, c≠root → a c=0)
    (sigma tau : Fin n → Fin q) (I : (S.cutData a sigma).Isomorphism (S.cutData a tau)) : sigma=tau := by
  have hv := unique_genus_root_vertices_fixed S hS a root hg hroot hz sigma tau I
  funext j
  exact (hv (sigma j)).symm.trans (I.cusp_eq j)

end WP.V5.Stage1.AnchoredLeading
