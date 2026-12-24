import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLogFlatten

/-! Choose a plateau that isolates one orbit from a finite family of marked charts. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

open Moving.FibreIntegral.Relative

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {i j : Index Y} {x y : Model d}
    [∀ i, LocallyOfFiniteType (Y i).ground] {l : Fin n}
    (m : Hermitian.Metric (line R l)) (u : Cutoff P)

namespace LogCorrection

structure Site (P : Pieces Y d) where
  chart : Index Y
  coord : Model d
  inside : coord ∈ (P chart).coordinates.domain

omit [∀ i, LocallyOfFiniteType (Y i).ground] in
theorem site_bump (R : P.Pairs) (s : Site P) (V : Finset (Site P)) :
    ∃ u : Cutoff P, u.target = s.chart ∧
      (∀ᶠ w in 𝓝 s.coord, u.weight w = 1) ∧
      ∀ t ∈ V, ∀ a : Fibre R t.chart u.target t.coord u.support, a.val.1 = s.coord := by
  obtain ⟨r,hr,hk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((P s.chart).coordinates.isOpen.mem_nhds s.inside)
  let K := Metric.closedBall s.coord r
  let bad (t : Site P) := Set.range (fun a : Fibre R t.chart s.chart t.coord K => a.val.1)
  let B := ⋃ t : ↥V, bad t.val
  have hB : B.Finite := by
    apply Set.finite_iUnion
    intro t
    let _ := fibre_finite R t.val.inside (isCompact_closedBall _ _) hk
    exact Set.finite_range _
  have hn : (B \ {s.coord})ᶜ ∈ 𝓝 s.coord :=
    (hB.sdiff).isClosed.isOpen_compl.mem_nhds (fun h => h.2 (Set.mem_singleton _))
  obtain ⟨a,ha,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (Metric.closedBall_mem_nhds s.coord hr) hn)
  let b : ContDiffBump s.coord := ⟨a / 2,a,half_pos ha,half_lt_self ha⟩
  refine ⟨⟨s.chart, Metric.closedBall s.coord a, isCompact_closedBall _ _,
    fun _ hw => hk (he hw).1, b, b.contDiff, fun _ => b.nonneg, ?_⟩,rfl,?_,?_⟩
  · intro z hz
    exact Metric.mem_closedBall.mpr (le_of_not_ge fun h => hz (b.zero_of_le_dist h))
  · filter_upwards [Metric.closedBall_mem_nhds s.coord b.rIn_pos] with w hw
    exact b.one_of_mem_closedBall hw
  intro t ht q
  have hv := he q.property.1
  have hw : q.val.1 ∈ B := Set.mem_iUnion.mpr
    ⟨⟨t,ht⟩,⟨q.val,hv.1,q.property.2⟩,rfl⟩
  by_contra h
  exact hv.2 ⟨hw,h⟩

end LogCorrection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
