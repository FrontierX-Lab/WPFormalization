import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakSmul

/-! Exterior products with a closed factor in the transgression formula. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge

variable {x : RealModel d} {a b : RealModel d → Alt d k} {A B : RealModel d → Alt d (k + 1)}


theorem Differentials.wedge_right (ha : Differentials a A x)
    {r : E → Alt d 2} (hr : Differentials r 0 x) :
    Differentials (fun y => W k 2 (a y) (r y)) (fun y => W (k + 1) 2 (A y) (r y)) x := by
  obtain ⟨h, h', f, hf, ht⟩ := ha
  obtain ⟨i, _, g, hg, hu⟩ := hr
  refine ⟨((W _ _).continuous.continuousAt.comp h).clm_apply i,
    ((W _ _).continuous.continuousAt.comp h').clm_apply i, fun j z => W _ _ (f j z) (g j z),
    fun j => ((actualRealContinuousWedge («E» := E) k 2).contDiff.comp (hf j)).clm_apply (hg j), ?_⟩
  filter_upwards [ht, hu] with y hy hz
  have h₁ := apply_limit (((W _ _).continuous.tendsto _).comp hy.1) hz.1
  have h₂ := apply_limit (((W _ _).continuous.tendsto _).comp hy.2) hz.1
  have h₃ := apply_limit (((W _ _).continuous.tendsto _).comp hy.1) hz.2
  have h₄ := h₂.add (h₃.const_smul ((-1 : ℤˣ) ^ k))
  simp only [Pi.zero_apply, _root_.map_zero, smul_zero, add_zero] at h₄
  refine ⟨h₁, h₄.congr' ?_⟩
  filter_upwards with p
  rw [actualReal_extDeriv_continuousWedge _ _
    ((hf p.1).differentiable (by simp) _) ((hg p.1).differentiable (by simp) _)]
  rfl

theorem Differentials.wedge_even {q : E → Alt d (2 * l)} (hq : Differentials q 0 x)
    (ha : Differentials a A x) :
    Differentials (fun y => W (2 * l) k (q y) (a y))
      (fun y => W (2 * l) (k + 1) (q y) (A y)) x := by
  obtain ⟨h, _, f, hf, ht⟩ := hq
  obtain ⟨i, i', g, hg, hu⟩ := ha
  refine ⟨((W _ _).continuous.continuousAt.comp h).clm_apply i,
    ((W _ _).continuous.continuousAt.comp h).clm_apply i', fun j z => W _ _ (f j z) (g j z),
    fun j => ((actualRealContinuousWedge («E» := E) (2 * l) k).contDiff.comp (hf j)).clm_apply
      (hg j), ?_⟩
  filter_upwards [ht, hu] with y hy hz
  have h₁ := apply_limit (((W _ _).continuous.tendsto _).comp hy.1) hz.1
  have h₂ := apply_limit (((W _ _).continuous.tendsto _).comp hy.2) hz.1
  have h₃ := apply_limit (((W _ _).continuous.tendsto _).comp hy.1) hz.2
  have hh : 2 * l + 1 + k = 2 * l + k + 1 := Nat.add_right_comm _ _ _
  have he {p t : ℕ} (e : p = t) (u : ℕ × E → Alt d p)
      (hv : Tendsto u (atTop ×ˢ 𝓝 y) (𝓝 0)) :
      Tendsto (fun r => e ▸ u r : ℕ × E → Alt d t) (atTop ×ˢ 𝓝 y) (𝓝 0) := by
    subst t
    exact hv
  simp only [Pi.zero_apply, _root_.map_zero, _root_.zero_apply] at h₂
  have h₄ := (he hh _ h₂).add h₃
  rw [zero_add] at h₄
  refine ⟨h₁, h₄.congr' ?_⟩
  filter_upwards with p
  rw [actualReal_extDeriv_continuousWedge _ _
    ((hf p.1).differentiable (by simp) _) ((hg p.1).differentiable (by simp) _)]
  simp only [pow_mul, neg_sq, one_pow, one_smul]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
