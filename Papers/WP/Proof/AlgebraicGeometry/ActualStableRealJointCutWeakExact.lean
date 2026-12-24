import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakLocal

/-! First-order scalar smoothing and exact one-forms. -/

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


variable {f : RealModel d → ℝ}

theorem approximate (hf : ContDiffAt ℝ 1 f x) :
    ∃ g : ℕ → E → ℝ, (∀ j, ContDiff ℝ ∞ (g j)) ∧
      ∀ᶠ y in 𝓝 x, Converges g f y ∧
        Converges (fun j => fderiv ℝ (g j)) (fderiv ℝ f) y := by
  obtain ⟨b, hb, hc, he⟩ := localize (r := 1) (hf.eventually (by simp))
  have hd (n : ℕ) (y : E) : fderiv ℝ (smooth b n) y = smooth (fderiv ℝ b) n y := by
    have hv : Continuous ((bump (r := 2 * d) n).normed volume) :=
      ((bump n).contDiff_normed (n := 1)).continuous
    exact (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hv.locallyIntegrable hb y).fderiv
  refine ⟨smooth b, smooth_all hb.continuous, ?_⟩
  filter_upwards [he.eventuallyEq_nhds] with y hy
  unfold Converges
  simp only [hy.eq_of_nhds, hd, hy.fderiv_eq]
  exact ⟨smooth_limit hb.continuous y, smooth_limit (hb.continuous_fderiv one_ne_zero) y⟩

def df (f : E → ℝ) (x : E) : Alt d 1 :=
  ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ f x)

theorem Differentials.exact (hf : ContDiffAt ℝ 1 f x) :
    Differentials (df f) 0 x := by
  obtain ⟨g, hs, ht⟩ := approximate hf
  let D := ofSubsingletonLIE (𝕜 := ℝ) («E» := E) (F := ℝ) (0 : Fin 1)
  let L := constOfIsEmptyLIE ℝ E ℝ (Fin 0)
  suffices h : Differentials (fun y => L (f y)) (df f) x from h.closed
  refine ⟨L.continuous.continuousAt.comp hf.continuousAt,
    D.continuous.continuousAt.comp (hf.continuousAt_fderiv one_ne_zero),
    fun j y => L (g j y), fun j => L.contDiff.comp (hs j), ?_⟩
  filter_upwards [ht] with y hy
  refine ⟨(L.continuous.tendsto _).comp hy.1, ?_⟩
  exact ((D.continuous.tendsto _).comp hy.2).congr'
    (Eventually.of_forall fun p => (extDeriv_constOfIsEmpty (g p.1) p.2).symm)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
