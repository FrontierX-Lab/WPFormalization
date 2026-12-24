import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTransport

/-! Active labels have disjoint full gaps and every returning one has the exact interior width. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.GenuineChildCut

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
  (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
  {x : ℝ} (hx : period o ho i G x)

include hc hv hb hx in
theorem neighboring_matrix (g : G) (hn : i ≠ move hG g i) :
    ∃ (k : G) (A : SL(2, ℝ)), move hG k i = move hG g i ∧
      same (matrix o ho i k) A ∧ neighbors A x := by
  obtain ⟨B, he, hB⟩ := matrix_aligned hG o ho i hc hv hb hx g hn
  have hd (p : ℤ) :
      ∃ k : G, move hG k i = move hG g i ∧ same (matrix o ho i k) (slide B (p * x)) := by
    obtain ⟨u, hu, hu'⟩ := shift_fix hG o ho i hx p
    exact ⟨g * u, by rw [move_mul, hu], by rw [matrix_mul]; exact he.mul hu'⟩
  have ht (p : ℤ) : 2 ≤ |tau (slide B (p * x))| := by
    obtain ⟨k, _, hk⟩ := hd p
    have h := matrix_trace o ho i k
    rcases hk with h'|h'
    · rwa [h'] at h
    rw [h'] at h
    simpa only [tau, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, ← neg_add, abs_neg]
      using h
  obtain ⟨p, hp, hq⟩ := sign_change hB hx.1 ht
  obtain ⟨k, hk, hk'⟩ := hd p
  exact ⟨k, _, hk, hk', slide_aligned hB _, hx.1, hp, hq⟩

include hc hv hb hx in
theorem return_region (g : G) (hn : i ≠ move hG g i) :
    ∃ (k : G) (A : SL(2, ℝ)), move hG k i = move hG g i ∧
      same (matrix o ho i k) A ∧ neighbors A x ∧
      region (event hG o ho i) (move hG g i) = {s | visible A x s} := by
  obtain ⟨k, A, hk, he, hA⟩ := neighboring_matrix hG o ho i hc hv hb hx g hn
  refine ⟨k, A, hk, he, hA, ?_⟩
  rw [wall_region_eq hG o ho i hc hv hb _ hn, ← hk]
  ext s
  rw [mem_ofPred_eq, direct_shadow hG o ho i hc hv k he hA.signs,
    same_wall_iff hG o ho i hx k he]
  rfl

include hc hv hb hx in
theorem event_interval (j : BoundaryWall U) (hn : i ≠ j) :
    IsPreconnected (region (event hG o ho i) j) := by
  by_cases h : ∃ g : G, move hG g i = j
  · obtain ⟨g, rfl⟩ := h
    obtain ⟨_, _, _, _, hA, he⟩ := return_region hG o ho i hc hv hb hx g hn
    rw [he, visible_interval hA]
    exact isPreconnected_Ioo
  rw [wall_region_eq hG o ho i hc hv hb _ hn]
  push Not at h
  simp only [h, false_and, exists_false, or_false, ofPred_mem_eq]
  exact shadow_interval o ho i hc hv hb j hn

abbrev awake := {j : BoundaryWall U // active (event hG o ho i) j}

def gap (j : awake hG o ho i) := region (event hG o ho i) j.val

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem awake.ne (j : awake hG o ho i) : i ≠ j.val :=
  j.property.choose_spec.choose_spec.1.1

include hc hv hb hx in
theorem gap_eq (j : awake hG o ho i) :
    gap hG o ho i j = {s | first (event hG o ho i) j.val s} := by
  refine Subset.antisymm ((regular_event hG o ho i hc hv hb).dominates j.property
    (event_interval hG o ho i hc hv hb hx j.val (awake.ne hG o ho i j))) ?_
  rintro s ⟨t, ht, _⟩
  exact ⟨t, ht⟩

include hc hv hb hx in
theorem gap_disjoint : Pairwise (fun j k => Disjoint (gap hG o ho i j) (gap hG o ho i k)) := by
  intro j k hn
  rw [gap_eq hG o ho i hc hv hb hx j, gap_eq hG o ho i hc hv hb hx k]
  exact Set.disjoint_left.mpr fun _ hj hk =>
    hn (Subtype.ext ((regular_event hG o ho i hc hv hb).unique hj hk))

end WP.Geometry.HyperbolicGaps.Normal
