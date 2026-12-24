import Papers.WP.Proof.Topology.Crosscut.ConvexRegionCrossing
import Vendor.PlanarJordan.Schoenflies.JordanClosed

noncomputable section
open Set Metric Schoenflies

namespace WP.Topology.DiskCrosscut

/-- A genuine (not necessarily polygonal) simple crosscut of a convex Jordan
region separates any path joining the two open boundary arcs. The second path
need not be simple. -/
theorem jordan_arc_crossing {C A P : Set Plane} {p q : Plane}
    (hC : IsJordanCurve C) (hA : IsArcBetween A p q) (hP : IsArcBetween P p q)
    (hAC : A ⊆ C) (hPC : P ∩ C ⊆ {p, q}) (hPsub : P ⊆ C ∪ inside C)
    (hconv : Convex ℝ (inside C)) (b : C(unitInterval, Plane))
    (hb : ∀ t ∈ Ioo (0 : unitInterval) 1, b t ∈ inside C)
    (hzero : b 0 ∈ A) (hzero_ne_p : b 0 ≠ p) (hzero_ne_q : b 0 ≠ q)
    (honeC : b 1 ∈ C) (honeA : b 1 ∉ A) :
    ∃ t ∈ Ioo (0 : unitInterval) 1, b t ∈ P := by
  have hsep := jordan_curve_theorem hC
  have hmeet : ∀ z ∈ A, z ∈ P → z = p ∨ z = q := by
    intro z hzA hzP
    simpa only [mem_insert_iff, mem_singleton_iff] using hPC ⟨hzP, hAC hzA⟩
  have hJ := jordan_curve_theorem (isJordanCurve_union hA hP hmeet)
  have hout : outside C ⊆ outside (A ∪ P) := by
    have hsub : outside C ⊆ (A ∪ P)ᶜ := by
      rintro z hz (hzA | hzP)
      · exact hz.1 (hAC hzA)
      · rcases hPsub hzP with hzC | hzin
        · exact hz.1 hzC
        · exact disjoint_left.mp disjoint_inside_outside hzin hz
    intro z hz
    refine ⟨hsub hz, fun hbounded => hsep.not_isBounded_outside (hbounded.subset ?_)⟩
    exact hsep.isConnected_outside.isPreconnected.subset_connectedComponentIn hz hsub
  have hpairs : IsRegionPair C (inside C) (outside C) := Or.inl ⟨rfl, rfl⟩
  have hpairJ : IsRegionPair (A ∪ P) (outside (A ∪ P)) (inside (A ∪ P)) :=
    Or.inr ⟨rfl, rfl⟩
  have hVU : inside (A ∪ P) ⊆ inside C :=
    fun z hz => (cell_subset_region_diff hsep hJ hpairs hpairJ hout subset_union_right hz).1
  have hfront : frontier (inside (A ∪ P)) ⊆ (inside C)ᶜ ∪ P := by
    rw [(IsRegionOf.inside (A ∪ P)).frontier_eq hJ]
    rintro z (hzA | hzP)
    · exact Or.inl fun hz => hz.1 (hAC hzA)
    · exact Or.inr hzP
  have hzcl : b 0 ∈ closure (inside (A ∪ P)) :=
    (IsRegionOf.inside (A ∪ P)).subset_closure hJ (Or.inl hzero)
  have hzP : b 0 ∉ P := by
    intro hz
    rcases hmeet (b 0) hzero hz with hp | hq
    · exact hzero_ne_p hp
    · exact hzero_ne_q hq
  have ho : b 1 ∉ closure (inside (A ∪ P)) := by
    intro ho
    have he := closure_cell_inter_curve hsep hJ (IsRegionOf.outside C) hpairJ hout
    have hmem : b 1 ∈ (A ∪ P) ∩ C := he ▸ ⟨ho, honeC⟩
    rcases hmem.1 with hA' | hP'
    · exact honeA hA'
    · have hend : b 1 = p ∨ b 1 = q := by
        simpa only [mem_insert_iff, mem_singleton_iff] using hPC ⟨hP', honeC⟩
      rcases hend with hp | hq
      · exact honeA (hp ▸ hA.left_mem)
      · exact honeA (hq ▸ hA.right_mem)
  exact convex_region_crossing b hconv hJ.isOpen_inside hVU hP.isArc.isClosed hfront hb hzcl hzP ho

end WP.Topology.DiskCrosscut
