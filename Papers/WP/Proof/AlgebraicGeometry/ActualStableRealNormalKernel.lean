import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalStripSum

/-! A gap reading for each active label by actual neighboring deck lengths or a direct shadow. -/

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
open scoped ENNReal

def generator {x : ℝ} (j : representatives hG o ho i x) (A : SL(2, ℝ)) : Prop :=
  neighbors A x ∧ ∃ g : G, move hG g i = j.val.val ∧ same (matrix o ho i g) A

def reading {x : ℝ} (j : representatives hG o ho i x) : ℝ≥0∞ := by
  classical
  exact if h : ∃ A, generator hG o ho i j A then
    ENNReal.ofReal (fourMarkedBoundaryGap x 0 (traceLength h.choose +
      traceLength (slide h.choose (-x))) / 2)
    else volume (shadow o ho i j.val.val)

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
  (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
  {x : ℝ} (hx : period o ho i G x)

include hc hv hb hx in
omit [DiscreteTopology G] in
theorem generator_gap {j : representatives hG o ho i x} {A : SL(2, ℝ)}
    (ha : generator hG o ho i j A) : gap hG o ho i j.val = {s | visible A x s} := by
  obtain ⟨hA, g, hg, he⟩ := ha
  rw [gap, wall_region_eq hG o ho i hc hv hb _ (awake.ne hG o ho i j.val), ← hg]
  ext s
  rw [mem_ofPred_eq, direct_shadow hG o ho i hc hv g he hA.signs,
    same_wall_iff hG o ho i hx g he]
  rfl

include hc hv hb hx in
theorem reading_eq (j : representatives hG o ho i x) :
    reading hG o ho i j = volume (gap hG o ho i j.val) := by
  classical
  unfold reading
  split_ifs with h
  · rw [generator_gap hG o ho i hc hv hb hx h.choose_spec, return_volume h.choose_spec.1]
  have hn (g : G) : move hG g i ≠ j.val.val := by
    intro hg
    have hj := awake.ne hG o ho i j.val
    rw [← hg] at hj
    obtain ⟨k, A, hk, he, hA⟩ := neighboring_matrix hG o ho i hc hv hb hx g hj
    exact h ⟨A, hA, k, hk.trans hg, he⟩
  rw [gap, wall_region_eq hG o ho i hc hv hb _ (awake.ne hG o ho i j.val)]
  simp only [hn, false_and, exists_false, or_false, ofPred_mem_eq]

include hc hv hb hx in
theorem reading_generator {j : representatives hG o ho i x} {A : SL(2, ℝ)}
    (ha : generator hG o ho i j A) :
    reading hG o ho i j = ENNReal.ofReal
      (fourMarkedBoundaryGap x 0 (traceLength A + traceLength (slide A (-x))) / 2) := by
  rw [reading_eq hG o ho i hc hv hb hx, generator_gap hG o ho i hc hv hb hx ha,
    return_volume ha.1]

end WP.Geometry.HyperbolicGaps.Normal
