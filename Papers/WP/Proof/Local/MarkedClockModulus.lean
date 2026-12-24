import Papers.WP.Proof.Local.MarkedClockInterpolation

/-! Uniform modulus in probability for the interpolated signed physical paths. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def irregular (r ε : ℝ) : Set C(I, ℝ) :=
  {f | ∃ x y : I, dist x y ≤ r ∧ ε ≤ dist (f x) (f y)}

theorem signedPath_modulus {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N in atTop, ChildLaw.conditionedChild N
      (signedPath N ⁻¹' irregular r ε) ≤ ENNReal.ofReal δ := by
  obtain ⟨r,hr,h⟩ := original_child_signed_modulus hδ (show 0 < ε/4 by positivity)
  refine ⟨r,hr,?_⟩
  filter_upwards [h,tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hr)] with N hn hd
  refine (measure_mono ?_).trans hn
  rintro t ⟨x,y,hxy,he⟩ ht
  have hy := signedPath_near ht hd.le y
  rw [abs_sub_comm] at hy
  have hh := (abs_sub_le _ _ _).trans (add_le_add (signedPath_near ht hd.le x)
    ((abs_sub_le _ _ _).trans (add_le_add (ht.2 x y hxy) hy)))
  rw [Real.dist_eq] at he
  linarith

theorem signedPath_sample {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ChildLaw.conditionedChild N
      {t | ∃ x : I, ε ≤ |signedPath N t x - signedSample N t x|} ≤ ENNReal.ofReal δ := by
  obtain ⟨r,hr,h⟩ := original_child_signed_modulus hδ (show 0 < ε/4 by positivity)
  filter_upwards [h,tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hr)] with N hn hd
  refine (measure_mono ?_).trans hn
  rintro t ⟨x,he⟩ ht
  have hh := (abs_sub_le _ _ _).trans (add_le_add (signedPath_near ht hd.le x) (ht.1 x))
  linarith

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
