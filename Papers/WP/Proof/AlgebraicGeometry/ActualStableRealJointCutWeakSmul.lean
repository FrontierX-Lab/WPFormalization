import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakExact

/-! Product rules for a continuously differentiable coefficient. -/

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



theorem apply_limit {Y Z ι : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {r : Filter ι}
    {L : Y →L[ℝ] Z} {y : Y} {F : ι → Y →L[ℝ] Z} {g : ι → Y}
    (hf : Tendsto F r (𝓝 L)) (hg : Tendsto g r (𝓝 y)) :
    Tendsto (fun i => F i (g i)) r (𝓝 (L y)) := by
  have hc : Continuous (fun p : (Y →L[ℝ] Z) × Y => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (L, y)).comp (hf.prodMk_nhds hg)

theorem Differentials.smul (h : Differentials a A x) {f : E → ℝ} (hf : ContDiffAt ℝ 1 f x) :
    Differentials (fun y => f y • a y)
      (fun y => realModelOneWedge (fderiv ℝ f y) (a y) + f y • A y) x := by
  obtain ⟨ha, hA, g, hg, ht⟩ := h
  obtain ⟨u, hu, hs⟩ := approximate hf
  let B := ContinuousLinearMap.smulRightL ℝ E (Alt d k)
  let L := alternatizeUncurryFinCLM (n := k) ℝ E ℝ
  have hd := hf.continuousAt_fderiv one_ne_zero
  refine ⟨hf.continuousAt.smul ha,
    (L.continuous.continuousAt.comp
      ((B.continuous.continuousAt.comp hd).clm_apply ha)).add (hf.continuousAt.smul hA),
    fun j y => u j y • g j y, fun j => (hu j).smul (hg j), ?_⟩
  filter_upwards [ht, hs] with y hy hz
  refine ⟨Tendsto.smul hz.1 hy.1, ?_⟩
  have hL := (L.continuous.tendsto _).comp (apply_limit ((B.continuous.tendsto _).comp hz.2) hy.1)
  exact (hL.add (Tendsto.smul hz.1 hy.2)).congr' (Eventually.of_forall fun p =>
    (realModel_extDeriv_fun_smul (u p.1) (g p.1) p.2 ((hu p.1).differentiable (by simp) _)
      ((hg p.1).differentiable (by simp) _)).symm)

theorem Differentials.smul_df {f u : E → ℝ} (hu : ContDiffAt ℝ 1 u x)
    (hf : ContDiffAt ℝ 1 f x) :
    Differentials (fun y => u y • df f y)
      (fun y => realModelOneWedge (fderiv ℝ u y) (df f y)) x := by
  simpa only [Pi.zero_apply, smul_zero, add_zero] using (Differentials.exact hf).smul hu

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
