import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedSwitch

/-! Remove the scalar normalization by the differential at the fixed centre. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

local notation "𝔻₀" => ball (0 : ℂ) 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {H : E → ℂ → ℂ} {μ : E → Coeff} {r : ℝ}

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
local notation "ν₀" => (((0 : E), (1 : ℂ)), ((0 : E), Complex.I))

theorem natural_near (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hr : 0 < r)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ y) r)
    (ha : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (Function.uncurry H) (y, 0))
    {w : ℂ} (hw : ‖w‖ < 1)
    (hh : ∀ᶠ v : E × ℂ in 𝓝 (x, w), DifferentiableAt ℂ (H v.1) v.2) :
    ∀ᶠ p : E × ℂ in 𝓝 (x, w), ContDiffAt ℝ ∞ (Function.uncurry H) p := by
  have hk := scaled_at hμ h₀ hr hs h hw hh
  filter_upwards [hk.eventually (by simp), continuousAt_fst.eventually
    (eventually_eventually_nhds.mpr (h.and ha))] with p hkp hh'
  have h' := hh'.mono fun _ hs' => hs'.1
  have ha' := hh'.mono fun _ hs' => hs'.2
  have hu : ContDiffAt ℝ ∞ (fun y => scale (H y)) p.1 := by
    have hz := dz_smooth (f := Function.uncurry H) ha'.self_of_nhds ν₀
    have hc : ContDiffAt ℝ ∞ (fun y => (y, (0 : ℂ))) p.1 :=
      contDiffAt_id.prodMk contDiffAt_const
    have he := Complex.conjCLE.contDiff.contDiffAt.comp p.1
      (hz.comp p.1 (f := fun y => (y, (0 : ℂ))) hc)
    apply he.congr_of_eventuallyEq
    filter_upwards [h', ha'] with y hy hay
    have hf := hy.2.2.2.1 0 (mem_ball_self hr)
    exact congrArg conj (vertical_hol (g := Function.uncurry H) hay hf).2.symm
  have hv : ContDiffAt ℝ ∞ (fun v : E × ℂ => scale (H v.1)) p :=
    hu.comp p (f := Prod.fst) contDiffAt_fst
  apply ((hkp.of_le (by simp)).mul (hv.inv (scale_ne h'.self_of_nhds))).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually h'] with v hv'
  exact (mul_div_cancel_left₀ _ (scale_ne hv')).symm.trans (div_eq_mul_inv _ _)

end WP.Analysis.PlanarRegularity.Beltrami
