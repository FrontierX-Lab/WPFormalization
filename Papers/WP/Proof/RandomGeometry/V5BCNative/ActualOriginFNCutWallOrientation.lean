import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNMarkedCutPathWalls

/-! A simple physical cut path crosses every actual wall in the
direction from the original initial cusp side to its final cusp side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set SimpleGraph

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree

variable {Γ : SurfaceGroup} {m : ℕ} (cut : Fin m → PSLAxis Γ)

local notation "G" => dualGraph Γ cut
local notation "V" => Vertex Γ cut

/-- For a literal dart of a simple original chamber path, its actual
traversal direction agrees with the wall sides of the two original
path endpoints. -/
theorem actual_origin_cut_path_wall_oriented_from_endpoints
    (hCut : IsSimpleCut Γ cut) {x y : V} (p : (G).Walk x y) (hp : p.IsPath)
    (d : (G).Dart) (hd : d ∈ p.darts) :
    let L := actualOriginCutDartWall cut d
    (positiveChamber Γ cut L x ↔ positiveChamber Γ cut L d.fst) ∧
      (positiveChamber Γ cut L y ↔ positiveChamber Γ cut L d.snd) := by
  classical
  induction p with
  | nil => simp at hd
  | @cons x z y hxz p ih =>
    have hTail : p.IsPath := by
      apply Walk.IsPath.mk'
      have hSupport := hp.support_nodup
      rw [Walk.support_cons] at hSupport
      exact (List.nodup_cons.mp hSupport).2
    have hEdgeNo : s(x,z) ∉ p.edges := by
      have h := hp.isTrail.edges_nodup
      rw [Walk.edges_cons] at h
      exact (List.nodup_cons.mp h).1
    rw [Walk.darts_cons,List.mem_cons] at hd
    rcases hd with hD | hD
    · subst d
      refine ⟨Iff.rfl,?_⟩
      obtain ⟨hF,hS⟩ := actual_origin_cut_dart_wall_frontiers cut
        (⟨(x,z),hxz⟩ : (G).Dart)
      have hSign := actual_origin_cut_path_edge_iff_separates Γ cut hCut
        (actualOriginCutDartWall cut (⟨(x,z),hxz⟩ : (G).Dart)) hxz.ne hF hS p hTail
      exact (not_not.mp (hEdgeNo ∘ hSign.mpr)).symm
    · let L := actualOriginCutDartWall cut d
      obtain ⟨hF,hS⟩ := actual_origin_cut_dart_wall_frontiers cut d
      have hd' : d.edge ∈ p.edges := List.mem_map.mpr ⟨d,hD,rfl⟩
      have hNo : d.edge ∉ (Walk.cons hxz Walk.nil : (G).Walk x z).edges := by
        rw [Walk.edges_cons,Walk.edges_nil,List.mem_singleton]
        intro h
        exact hEdgeNo (h ▸ hd')
      have hStep : (Walk.cons hxz Walk.nil : (G).Walk x z).IsPath :=
        Walk.IsPath.nil.cons (by simpa using hxz.ne)
      have hSign := actual_origin_cut_path_edge_iff_separates Γ cut hCut L
        d.adj.ne hF hS (Walk.cons hxz Walk.nil) hStep
      have hLift := ih hTail hD
      exact ⟨(not_not.mp (hNo ∘ hSign.mpr)).trans hLift.1,hLift.2⟩

end WP.V5.Brownian.BC
