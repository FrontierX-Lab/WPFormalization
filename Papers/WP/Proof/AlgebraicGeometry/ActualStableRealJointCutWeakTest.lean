import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakSmul

/-! Testing a continuous form and its exterior differential against a smooth scalar. -/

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


def tested (χ : E → ℝ) (a : E → Alt d k) (A : E → Alt d (k + 1)) (x : E) :=
  realModelOneWedge (fderiv ℝ χ x) (a x) + χ x • A x

variable {χ : RealModel d → ℝ} {U : Set (RealModel d)}

theorem tested_off (hx : x ∉ tsupport χ) :
    tested χ a A x = 0 := by
  have hz : χ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.self_of_nhds
  simp only [tested, realModelOneWedge, fderiv_of_notMem_tsupport ℝ hx, hz, zero_smul,
    ContinuousLinearMap.zero_smulRight, ← alternatizeUncurryFinCLM_apply, _root_.map_zero,
    add_zero]

theorem tested_continuous (hχ : Test χ U)
    (h : ∀ y ∈ U, Differentials a A y) : Continuous (tested χ a A) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : y ∈ tsupport χ
  · exact ((h y (hχ.2.2 hy)).smul
      (hχ.1.contDiffAt.of_le (by simp))).2.1
  apply (continuousAt_const (y := (0 : Alt d (k + 1)))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
  exact tested_off hz

theorem tested_integrable (hχ : Test χ U) (h : ∀ y ∈ U, Differentials a A y)
    (v : Fin (k + 1) → E) : Integrable (fun y => tested χ a A y v) := by
  refine ((tested_continuous hχ h).eval continuous_const).integrable_of_hasCompactSupport ?_
  apply IsCompact.of_isClosed_subset (show IsCompact (tsupport χ) from hχ.2.1)
    (isClosed_tsupport _)
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro y hy
  by_contra hn
  apply hy
  change tested χ a A y v = 0
  rw [tested_off hn]
  rfl

theorem tested_limit {f : ℕ → E → Alt d k}
    (hχ : ContDiff ℝ ∞ χ) (ht : Converges f a x)
    (hd : Converges (fun j => extDeriv (f j)) A x) :
    Converges (fun j => tested χ (f j) (extDeriv (f j))) (tested χ a A) x := by
  let B := ContinuousLinearMap.smulRightL ℝ E (Alt d k)
  let L := alternatizeUncurryFinCLM (n := k) ℝ E ℝ
  have hc := (hχ.continuous_fderiv (by simp)).tendsto x
  exact ((L.continuous.tendsto _).comp
    (apply_limit (((B.continuous.tendsto _).comp hc).comp tendsto_snd) ht)).add
      (((hχ.continuous.tendsto x).comp tendsto_snd).smul hd)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
