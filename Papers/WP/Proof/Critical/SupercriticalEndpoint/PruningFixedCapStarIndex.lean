import Papers.WP.Proof.RandomGeometry.PlanarCutTreeStar
import Papers.WP.Proof.Critical.CutSingleRootStar
import Papers.WP.Proof.RandomGeometry.PrimitiveOneEdgeClassification

/-! A literal planar cut child of degree one is the cap vertex of its
original labelled one-waist star. The raw vertex itself is transported. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped Classical BigOperators

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.Critical WP.RandomGeometry WP.RandomGeometry.PlanarCut

theorem original_star_unique_genus_zero {g n k : ℕ} (hg : 1 ≤ g)
    (q : PlanarLabelBlocks n 1 (fun _ => k))
    (c : Fin (generalPlanarStarCut g n 1 (fun _ => k) q).components)
    (h : (generalPlanarStarCut g n 1 (fun _ => k) q).genus c = 0) :
    c = Fin.succ (0 : Fin 1) := by
  have hne : c ≠ (0 : Fin 2) := by
    intro hc
    rw [hc] at h
    have : g = 0 := h
    omega
  apply Fin.eq_of_val_eq
  have hv : c.val < 2 := c.isLt
  have h₀ : c.val ≠ 0 := fun h₀ => hne (Fin.eq_of_val_eq h₀)
  change c.val = 1
  omega

theorem degree_one_planar_child_has_actual_one_waist_star {g n : ℕ}
    (D : MulticurveCutData n 1) (hg : 1 ≤ g)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ d, D.genus d) + 1 + 1 = g + D.components)
    (v : Fin D.components) (hPlanar : D.genus v = 0)
    (hCuff : CutGraphData.degree D v = 1) :
    let k := CutGraphData.cuspCount D v
    ∃ (q : PlanarLabelBlocks n 1 (fun _ => k))
      (_ : MulticurveCutData.Isomorphism D (generalPlanarStarCut g n 1 (fun _ => k) q)),
      ∀ a' : MulticurveCutData.Isomorphism D (generalPlanarStarCut g n 1 (fun _ => k) q),
        a'.vertexEquiv v = Fin.succ (0 : Fin 1) := by
  intro k
  have hTwo : D.components = 2 := by
    rcases OneEdgeCut.components_one_or_two D hConn with hOne | hTwo
    · obtain ⟨a,ha,hu⟩ := CutGraphData.degree_one_unique_halfEdge D v hCuff
      have hAll (b : Fin 1 × Fin 2) : D.edgeVertex b = v := by
        apply Fin.ext
        have hv := v.isLt
        have hb := (D.edgeVertex b).isLt
        omega
      have hEq : ((0,0) : Fin 1 × Fin 2) = (0,1) :=
        (hu _ (hAll _)).trans (hu _ (hAll _)).symm
      exact ((by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd hEq)).elim
    · exact hTwo
  have hK : (D.cuspSet {v}).card = k := by
    simp only [k,CutGraphData.cuspCount,Fintype.card_subtype,
      MulticurveCutData.cuspSet,Finset.mem_singleton]
  have hP (e : Fin 1) : ∃ S : Finset (Fin n), D.PlanarSide e S ∧ S.card = k := by
    rw [Fin.eq_zero e]
    exact ⟨_,OneEdgeCut.genus_zero_planarSide D hConn hTwo v hPlanar,hK⟩
  obtain ⟨q,⟨a⟩⟩ := one_edge_exists_generalPlanarStar_iso D hg rfl (fun _ => k) hConn hEuler hP
  exact ⟨q,a.symm,fun a' => original_star_unique_genus_zero hg q _ ((a'.genus_eq v).trans hPlanar)⟩

end WP.V5.Stage1.PruningAttachment
