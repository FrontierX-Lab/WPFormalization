import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickFactorArea

/-! A bounded test coordinate near an ordinary point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits


open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling

open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Spectral.ActualCuspCountProof
open Physical.Liouville
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ


theorem coord_area {g : ℂ → FilledPoint Γ} {z : ℂ} (hg : Immerses Γ g z)
    {q : _} (hy : g z ∈ (chartAt ℂ (oldPoint Γ q)).source) :
    Complex.normSq (deriv (chartAt ℂ (oldPoint Γ q) ∘ g) z) =
      2 * Real.exp (areaLog g z) * (chartAt ℂ (oldPoint Γ q) (g z)).im ^ 2 := by
  let b := chartAt ℂ (oldPoint Γ q)
  let a := b ∘ g
  have hc := coordinate Γ hg hy
  have hm := old_parameter Γ q _ hy
  obtain ⟨u, hu, _⟩ := hm
  have hp : 0 < (a z).im := by
    change (u : ℂ) = a z at hu
    rw [← hu]
    exact u.im_pos
  have ht : 0 < Complex.normSq (deriv a z) := Complex.normSq_pos.mpr hc.2
  have h : PullMetric (branchLog a z) a z := by
    refine ⟨hp, hc.1.differentiableAt, ?_⟩
    rw [branchLog, Real.exp_log (by positivity)]
    field_simp
  have hr : ReadsArea g z (branchLog a z) := by
    refine ⟨a,h,?_⟩
    filter_upwards [hc.1.eventually_analyticAt,
      hg.1.continuousAt.eventually (b.open_source.mem_nhds hy)] with v hv hm
    exact ⟨hv.differentiableAt,old_parameter Γ q _ hm⟩
  rw [hr.eq]
  exact h.2.2.symm

theorem reading_area (f : FilledPoint Γ → ℂ) {p : FilledPoint Γ}
    (ho : p ∈ range (oldPoint Γ)) (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝 p, ∀ (g : ℂ → FilledPoint Γ) (z : ℂ),
      g z = y → Immerses Γ g z →
      Complex.normSq (deriv (f ∘ g) z) ≤ B * Real.exp (areaLog g z) := by
  obtain ⟨q,rfl⟩ := ho
  let p := oldPoint Γ q
  let b := chartAt ℂ p
  let F := f ∘ b.symm
  have hm : p ∈ b.source := mem_chart_source _ _
  have hv := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
    (chart_mem_maximalAtlas p) (b.map_source hm)
  have hd : ContDiffAt ℂ ∞ F (b p) :=
    (hf.comp_of_eq (hv.of_le (by simp)) (b.left_inv hm)).contDiffAt
  let A := fun v : ℂ => Complex.normSq (deriv F v) * (2 * v.im ^ 2)
  have ha : ContinuousAt A (b p) := by
    have h₁ : ContinuousAt (deriv F) (b p) :=
      (hd.derivWithin (m := 0) (by simp)).continuousAt
    exact (Complex.continuous_normSq.continuousAt.comp h₁).mul
      (continuousAt_const.mul (Complex.continuous_im.continuousAt.pow _))
  refine ⟨A (b p) + 1, add_nonneg (mul_nonneg (Complex.normSq_nonneg _) (by positivity))
    zero_le_one, ?_⟩
  have h₁ := b.continuousAt hm
  filter_upwards [b.open_source.mem_nhds hm, h₁.eventually
    (ha.eventually (gt_mem_nhds (lt_add_one _))), h₁.eventually
    ((hd.of_le (m := 1) (by simp)).eventually (by simp))] with y hy hb hd'
  rintro g z rfl hg
  have h : f ∘ g =ᶠ[𝓝 z] F ∘ (b ∘ g) := by
    filter_upwards [hg.1.continuousAt.eventually (b.open_source.mem_nhds hy)] with t ht
    simp only [F,Function.comp_apply,b.left_inv ht]
  have hd₀ : DifferentiableAt ℂ F ((b ∘ g) z) := hd'.differentiableAt (by simp)
  rw [h.deriv_eq,deriv_comp z hd₀
    (coordinate Γ hg hy).1.differentiableAt,Complex.normSq_mul,coord_area Γ hg hy]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (show A (b (g z)) ≤ A (b p) + 1 from le_of_lt hb) (Real.exp_pos _).le)
  simp only [A,b,p,Function.comp_apply]
  ring

end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
