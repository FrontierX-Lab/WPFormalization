import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiFlux

/-! Integration of a directional derivative between two concentric circles. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

variable {f : ℂ → ℂ} {a b : ℝ}

set_option backward.isDefEq.respectTransparency false in
private theorem regularity (v : ℂ) (ha : 0 ≤ a)
    (h : ∀ z : ℂ, ‖z‖ ∈ Icc a b → ContDiffAt ℝ 1 f z) :
    ContinuousOn (fun p : ℝ × ℝ => p.1 • fderiv ℝ f (ray p.1 p.2) v)
      (Icc a b ×ˢ Icc (-π) π) ∧
    ContinuousOn (Function.uncurry (part f v)) (Icc a b ×ˢ Icc (-π) π) := by
  have hs (r : ℝ) (hr : r ∈ Icc a b) (θ : ℝ) : ContDiffAt ℝ 1 f (ray r θ) :=
    h _ (by rw [ray_norm, abs_of_nonneg (ha.trans hr.1)]; exact hr)
  let K := Icc a b ×ˢ Icc (-π) π
  have hc : ContinuousOn (fun p : ℝ × ℝ => f (ray p.1 p.2)) K := fun p hp =>
    ((hs _ hp.1 _).continuousAt.comp (f := fun q : ℝ × ℝ => ray q.1 q.2)
      continuous_ray.continuousAt).continuousWithinAt
  have hd : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ f (ray p.1 p.2)) K := fun p hp =>
    (((hs _ hp.1 _).continuousAt_fderiv one_ne_zero).comp
      (f := fun q : ℝ × ℝ => ray q.1 q.2) continuous_ray.continuousAt).continuousWithinAt
  have hg : ContinuousOn (fun p : ℝ × ℝ => p.1 • fderiv ℝ f (ray p.1 p.2) v) K :=
    continuous_fst.continuousOn.smul (hd.clm_apply continuousOn_const)
  have hp : ContinuousOn (Function.uncurry (part f v)) K :=
    ((continuous_rad v).comp continuous_snd).continuousOn.smul (hc.add
      (continuous_fst.continuousOn.smul (hd.clm_apply
        (continuous_unit.comp continuous_snd).continuousOn)))
  exact ⟨hg, hp⟩

private theorem radial_integral (v : ℂ) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ z : ℂ, ‖z‖ ∈ Icc a b → ContDiffAt ℝ 1 f z)
    (θ : ℝ) (hθ : θ ∈ Ioo (-π) π) :
    (∫ r in Ioo a b, part f v r θ) =
      rad v θ • (b • f (ray b θ) - a • f (ray a θ)) := by
  have hs (r : ℝ) (hr : r ∈ Icc a b) : DifferentiableAt ℝ f (ray r θ) :=
    (h _ (by rw [ray_norm, abs_of_nonneg (ha.trans hr.1)]; exact hr)).differentiableAt
      one_ne_zero
  have hp := (regularity v ha h).2
  have hu : ContinuousOn (fun r => part f v r θ) (Icc a b) :=
    hp.comp (f := fun r => (r, θ)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr, Ioo_subset_Icc_self hθ⟩)
  have hd : ∀ r ∈ uIcc a b, HasDerivAt (fun s => rad v θ • (s • f (ray s θ)))
      (part f v r θ) r := fun r hr => radial v r θ (hs r (by rwa [uIcc_of_le hab] at hr))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, smul_sub]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hu.integrableOn_Icc)

theorem annulus (v : ℂ) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ z : ℂ, ‖z‖ ∈ Icc a b → ContDiffAt ℝ 1 f z) :
    (∫ z in {z | ‖z‖ ∈ Ioo a b}, fderiv ℝ f z v) =
      ∫ θ in Ioo (-π) π, rad v θ • (b • f (ray b θ) - a • f (ray a θ)) := by
  have hs (r : ℝ) (hr : r ∈ Icc a b) (θ : ℝ) : ContDiffAt ℝ 1 f (ray r θ) :=
    h _ (by rw [ray_norm, abs_of_nonneg (ha.trans hr.1)]; exact hr)
  let K := Icc a b ×ˢ Icc (-π) π
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨hg,hp⟩ := regularity v ha h
  have hi : IntegrableOn (fun p : ℝ × ℝ => p.1 • fderiv ℝ f (ray p.1 p.2) v)
      (Ioo a b ×ˢ Ioo (-π) π)
      ((volume : Measure ℝ).prod volume) :=
    (hg.integrableOn_compact hK).mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hj : Integrable (Function.uncurry (part f v))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict]
    exact (hp.integrableOn_compact hK).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  refine (strip a b ha (fun z => fderiv ℝ f z v)).trans ((setIntegral_prod _ hi).trans ?_)
  trans (∫ r in Ioo a b, ∫ θ in Ioo (-π) π, part f v r θ)
  · exact setIntegral_congr_fun measurableSet_Ioo (fun r hr =>
      angular_integral v r (hs r (Ioo_subset_Icc_self hr)))
  rw [integral_integral_swap hj]
  exact setIntegral_congr_fun measurableSet_Ioo (radial_integral v ha hab h)

end WP.Analysis.PlanarRegularity.Beltrami
