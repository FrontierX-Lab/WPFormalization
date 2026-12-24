import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiJumpFlux
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiAnnulus

/-! Green's identity for a radial matching across the unit circle. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

theorem green {f : ℂ → ℂ} (h : ∀ z, ‖z‖ ≠ 1 → ContDiffAt ℝ 1 f z)
    (hf : Matches f) (hc : HasCompactSupport f) (v : ℂ)
    (hi : Integrable (fun z => fderiv ℝ f z v)) :
    ∫ z, fderiv ℝ f z v = 0 := by
  obtain ⟨A, hA⟩ := (hc.isCompact.union (hc.fderiv ℝ).isCompact).isBounded.subset_ball 0
  let R := max A 2
  have hR : 1 < R := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hn (z : ℂ) (hz : R ≤ ‖z‖) : f z = 0 ∧ fderiv ℝ f z = 0 := by
    have h₁ : z ∉ ball (0 : ℂ) A :=
      fun ht => (not_lt_of_ge ((le_max_left A 2).trans hz)) (mem_ball_zero_iff.mp ht)
    exact ⟨image_eq_zero_of_notMem_tsupport (fun hs => h₁ (hA (Or.inl hs))),
      image_eq_zero_of_notMem_tsupport (fun hs => h₁ (hA (Or.inr hs)))⟩
  refine tendsto_nhds_unique_of_eventuallyEq
    (radial_limit hi (R := R) (fun z hz => by rw [(hn z hz).2]; rfl))
    (boundary_limit h hf v) ?_
  filter_upwards [collar] with r hr
  have hi₁ : ∀ z : ℂ, ‖z‖ ∈ Icc 0 r → ContDiffAt ℝ 1 f z :=
    fun z hz => h z (lt_of_le_of_lt hz.2 hr.2.1).ne
  have hi₂ : ∀ z : ℂ, ‖z‖ ∈ Icc r⁻¹ R → ContDiffAt ℝ 1 f z :=
    fun z hz => h z (lt_of_lt_of_le hr.2.2.1 hz.1).ne'
  have hi₃ (θ : ℝ) : f (ray R θ) = 0 := (hn _ (by
    rw [ray_norm, abs_of_pos (zero_lt_one.trans hR)])).1
  have hb (s : ℝ) (hs : 0 < s) (hs' : s ≠ 1) :
      IntegrableOn (boundary f v s) (Ioo (-π) π) :=
    (boundary_continuous h v hs hs').continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  rw [annulus v le_rfl hr.1.le hi₁,
    annulus v (inv_pos.mpr hr.1).le (show r⁻¹ ≤ R from hr.2.2.2.le.trans (le_max_right _ _)) hi₂,
    integral_sub (hb _ hr.1 hr.2.1.ne) (hb _ (inv_pos.mpr hr.1) hr.2.2.1.ne')]
  simp only [hi₃, boundary, zero_smul, smul_zero, sub_zero, zero_sub, smul_neg, integral_neg]
  rw [sub_eq_add_neg]

end WP.Analysis.PlanarRegularity.Beltrami
