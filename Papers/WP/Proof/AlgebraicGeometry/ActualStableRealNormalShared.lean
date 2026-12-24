import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalChordTest

/-! A direct shadow contains a ray avoiding every translate with a shared vertex. -/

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


theorem balanced.disjoint {A : SL(2, ℝ)} {s : ℝ} (h : balanced A s)
    (ht : tau A ≠ 0) (u v : ℝ) : A • fermiPoint u s ≠ fermiPoint v s := by
  obtain ⟨r, hr, hl, hd⟩ := h
  intro e
  have hf := ((crossing_iff A s u v).mp e).1
  have hb : bias A s = r * tau A := by rw [bias, hl, hd, ← mul_add]; rfl
  rw [hb, ← one_add_mul, ← one_sub_mul, ← mul_assoc, ← mul_assoc,
    mul_left_inj' ht] at hf
  exact (mul_pos (Real.exp_pos (-v)) (show 0 < 1 + r by linarith)).not_ge
    (hf.trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hr))).le

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)

include hx in
omit [DiscreteTopology G] in
theorem shared_target {g : G} {A : SL(2, ℝ)} (ha : same (matrix o ho i g) A)
    {s : ℝ} (hs : balanced A s) {k : G} (hk : move hG k i = move hG g i) (u v : ℝ) :
    k • ray o ho i s u ≠ ray o ho i s v := by
  obtain ⟨p,hp⟩ := fix_shift hG o ho i hx (g⁻¹ * k)
    (by rw [move_mul, hk, move_inv])
  have ht := ha.mul hp
  rw [← matrix_mul, mul_inv_cancel_left] at ht
  rw [Ne, matrix_ray, ht.applied]
  refine (hs.slides (p * x)).disjoint ?_ u v
  have ht' := matrix_trace o ho i k
  have hu : |tau (slide A (p * x))| = |tau (matrix o ho i k)| := by
    rcases ht with h|h
    · rw [h]; rfl
    rw [h]
    simp only [slide,tau,Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply,← neg_add,abs_neg]
  intro h
  rw [h, abs_zero] at hu
  linarith

include hc hv hb hx in
theorem choose_chord {j : BoundaryWall U} (hn : i ≠ j) :
    ∃ s, s ∈ shadow o ho i j ∧ ∀ (k : G), move hG k i = j →
      ∀ u v, k • ray o ho i s u ≠ ray o ho i s v := by
  by_cases h : incoming hG i j
  · obtain ⟨g,rfl⟩ := h
    obtain ⟨A,ha,hA⟩ := matrix_aligned hG o ho i hc hv hb hx g hn
    obtain ⟨s,hs⟩ := exists_balanced hA
    exact ⟨s,(direct_shadow hG o ho i hc hv g ha hA s).mpr (hs.direct_ray hA),
      fun k hk => shared_target hG o ho i hx ha hs hk⟩
  have hm := start_mem o ho j 0
  obtain ⟨s,t,ht,he⟩ := ray_covers o ho i hv _
    (hc.frontier_subset (j.property.choose_spec.2 hm))
  exact ⟨s,(wall_region o ho i j hc hv hb hn s).mp ⟨t,ht,he.symm ▸ hm⟩,
    fun k hk => (h ⟨_,hk⟩).elim⟩

end WP.Geometry.HyperbolicGaps.Normal
