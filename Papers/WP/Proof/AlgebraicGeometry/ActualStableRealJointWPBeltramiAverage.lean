import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiMean

/-! L² observation by averaging a fixed-radius disc along a segment. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric

private def kernel (r : ℝ) : Plane :=
  indicatorConstLp 2 measurableSet_ball (measure_ball_lt_top (x := (0 : ℂ)) (r := r)).ne 1

def average (r : ℝ) (x : ℂ) : Plane →L[ℂ] ℂ :=
  innerSL ℂ (Lp.compMeasurePreserving _ (measurePreserving_sub_right volume x) (kernel r))

theorem average_continuous (r : ℝ) : Continuous (average r) := by
  let g (x : ℂ) : C(ℂ, ℂ) := ⟨fun z => z - x, continuous_id.sub continuous_const⟩
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g (continuous_snd.sub continuous_fst)
  exact (innerSL ℂ).continuous.comp ((continuous_const (y := kernel r)).compMeasurePreservingLp
    hg (fun x => measurePreserving_sub_right volume x) (by simp))

theorem average_apply (r : ℝ) (x : ℂ) (p : Plane) :
    average r x p = ∫ z in ball 0 r, p (x + z) := by
  have hk : kernel r =ᵐ[volume] (ball (0 : ℂ) r).indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hu := (Lp.coeFn_compMeasurePreserving (kernel r)
    (measurePreserving_sub_right volume x)).trans
      ((measurePreserving_sub_right volume x).quasiMeasurePreserving.ae hk)
  change ⟪_, p⟫_ℂ = _
  rw [L2.inner_def, ← integral_add_left_eq_self _ x, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae hu] with z hz
  rw [hz, RCLike.inner_apply']
  simp only [add_sub_cancel_left]
  by_cases h : z ∈ ball (0 : ℂ) r <;> simp [indicator, h]

def line (a b : ℂ) (t : ℝ) : ℂ := a + t • (b - a)

def scan (r : ℝ) (a b : ℂ) : Plane →L[ℂ] ℂ :=
  ∫ t in Ioc (0 : ℝ) 1, average r (line a b t)

theorem scan_apply (r : ℝ) (a b : ℂ) (p : Plane) :
    scan r a b p = ∫ t in Ioc (0 : ℝ) 1, ∫ z in ball 0 r, p (line a b t + z) := by
  have hc : Continuous (fun t => average r (line a b t)) :=
    (average_continuous r).comp (continuous_const.add (continuous_id.smul continuous_const))
  rw [scan, ContinuousLinearMap.integral_apply
    (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  simp_rw [average_apply]

end WP.Analysis.PlanarRegularity.Beltrami
