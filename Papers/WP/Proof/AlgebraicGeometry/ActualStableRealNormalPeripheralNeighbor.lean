import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTip

/-! A primitive exterior generator at an active exit has an adjacent negative trace. -/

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

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)

omit [DiscreteTopology G] in
include hc hv hb hx in
theorem translated_region (g : G) (hn : i ≠ move hG g i)
    {A : SL(2, ℝ)} (ha : same (matrix o ho i g) A) (k : ℤ)
    (h : neighbors (slide A (k * x)) x) :
    region (event hG o ho i) (move hG g i) =
      Ioo (leftTip (slide A (k * x))) (rightTip (slide A (k * x)) x) := by
  obtain ⟨f, hf, he⟩ := shift_fix hG o ho i hx k
  have hu : same (matrix o ho i (g * f)) (slide A (k * x)) := by
    rw [matrix_mul]
    exact ha.mul he
  have hm : move hG (g * f) i = move hG g i := by rw [move_mul, hf]
  rw [wall_region_eq hG o ho i hc hv hb _ hn, ← hm, ← visible_interval h]
  ext s
  rw [mem_ofPred_eq, direct_shadow hG o ho i hc hv (g * f) hu h.signs,
    same_wall_iff hG o ho i hx _ hu]
  rfl

omit [DiscreteTopology G] in
include hG hx in
theorem normalized_slide {g : G} {A : SL(2, ℝ)} (ha : same (matrix o ho i g) A)
    (hA : aligned A) : ∃ k : ℤ, neighbors (slide A (k * x)) x := by
  have ht (p : ℤ) : 2 ≤ |tau (slide A (p * x))| := by
    obtain ⟨f, _, hf⟩ := shift_fix hG o ho i hx p
    have he := matrix_trace o ho i (g * f)
    rw [matrix_mul] at he
    rcases ha.mul hf with h|h
    · unfold slide
      rwa [h] at he
    rw [h] at he
    simpa only [slide, tau, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, ← neg_add, abs_neg]
      using he
  obtain ⟨p, hp, hq⟩ := sign_change hA hx.1 ht
  exact ⟨p, slide_aligned hA _, hx.1, hp, hq⟩

include hc hv hb hx in
theorem active_contact (j : awake hG o ho i) (hj : ¬ incoming hG i j.val)
    {g : G} (hn : i ≠ move hG g i) {A : SL(2, ℝ)}
    (ha : same (matrix o ho i g) A) (hA : aligned A) (ht : 2 ≤ tau A)
    (he : gap hG o ho i j = Ioo (farTip A) (leftTip A)) : neighbors A x := by
  obtain ⟨k, hk⟩ := normalized_slide hG o ho i hx ha hA
  have hd := isolated hG o ho i hc hv hb hx j hj (k := move hG g i) ⟨g, rfl⟩
  rw [he, translated_region hG o ho i hc hv hb hx g hn ha k hk] at hd
  have hr : leftTip A < rightTip (slide A (k * x)) x := by
    have hc' := hA.2.2.1
    have hv' := (tip_at hA ht).2
    apply Real.log_lt_log (div_pos hv' hc')
    obtain ⟨e, _, f, _⟩ := slide_entries A (k * x)
    rw [e, f, div_lt_div_iff₀ hc' (mul_pos hc' (Real.exp_pos _))]
    have h₁ := mul_pos (rate_pos A) (mul_pos hc' (Real.exp_pos (k * x / 2)))
    have h₂ := mul_pos (mul_pos (Real.exp_pos (x / 2))
      (rate_pos (slide (slide A (k * x)) (-x)))) hc'
    linarith
  have hl : leftTip A ≤ leftTip (slide A (k * x)) := by
    by_contra! h
    have ha' := Set.nonempty_Ioo.mp (he ▸ gap_nonempty hG o ho i j)
    obtain ⟨s, hs, hs'⟩ := exists_between (max_lt ha' h)
    exact Set.disjoint_left.mp hd ⟨(max_lt_iff.mp hs).1, hs'⟩
      ⟨(max_lt_iff.mp hs).2, hs'.trans hr⟩
  have h₀ := (normalized_tip hA ht hk ⟨k, rfl⟩).2 hl
  rwa [h₀, slide_zero] at hk

end WP.Geometry.HyperbolicGaps.Normal
