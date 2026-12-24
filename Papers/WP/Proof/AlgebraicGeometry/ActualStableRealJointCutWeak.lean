import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesPrimitivePower
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurn

/-! Local smooth approximation of a form together with its exterior differential. -/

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


def Converges {Y : Type} [TopologicalSpace Y] (u : ℕ → E → Y) (f : E → Y) (x : E) :=
  Tendsto (fun p : ℕ × E => u p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))

def Differentials (a : E → Alt d k) (A : E → Alt d (k + 1)) (x : E) : Prop :=
  ContinuousAt a x ∧ ContinuousAt A x ∧
  ∃ f : ℕ → E → Alt d k, (∀ j, ContDiff ℝ ∞ (f j)) ∧
    ∀ᶠ y in 𝓝 x, Converges f a y ∧ Converges (fun j => extDeriv (f j)) A y

variable {x : RealModel d} {a b : RealModel d → Alt d k} {A B : RealModel d → Alt d (k + 1)}


theorem Differentials.congr (h : Differentials a A x) (he : b =ᶠ[𝓝 x] a)
    (hf : B =ᶠ[𝓝 x] A) : Differentials b B x := by
  obtain ⟨ha, hA, f, hs, ht⟩ := h
  refine ⟨ha.congr_of_eventuallyEq he, hA.congr_of_eventuallyEq hf, f, hs, ?_⟩
  filter_upwards [he, hf, ht] with y h₁ h₂ h₃
  unfold Converges
  rw [h₁, h₂]
  exact h₃

theorem Differentials.add (h : Differentials a A x) (h' : Differentials b B x) :
    Differentials (a + b) (A + B) x := by
  obtain ⟨ha, hA, f, hs, ht⟩ := h
  obtain ⟨hb, hB, g, hr, hu⟩ := h'
  refine ⟨ha.add hb, hA.add hB, f + g, fun j => (hs j).add (hr j), ?_⟩
  filter_upwards [ht, hu] with y hy hz
  refine ⟨Tendsto.add hy.1 hz.1, ?_⟩
  exact (Tendsto.add hy.2 hz.2).congr' (Eventually.of_forall fun p =>
    (extDeriv_add ((hs p.1).differentiable (by simp) p.2)
      ((hr p.1).differentiable (by simp) p.2)).symm)

theorem Differentials.smooth (ha : ContDiff ℝ ∞ a) : Differentials a (extDeriv a) x := by
  have hd : ContDiff ℝ ∞ (extDeriv a) :=
    (alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp (ha.fderiv_right (by simp))
  exact ⟨ha.continuous.continuousAt, hd.continuous.continuousAt, fun _ => a,
    fun _ => ha, Eventually.of_forall fun y =>
      ⟨(ha.continuous.tendsto y).comp tendsto_snd, (hd.continuous.tendsto y).comp tendsto_snd⟩⟩

theorem Differentials.closed (h : Differentials a A x) : Differentials A 0 x := by
  obtain ⟨_, hA, f, hs, ht⟩ := h
  refine ⟨hA, continuousAt_const, fun j => extDeriv (f j), fun j =>
    (alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp ((hs j).fderiv_right (by simp)), ?_⟩
  filter_upwards [ht] with y hy
  refine ⟨hy.2, ?_⟩
  apply tendsto_nhds_of_eventually_eq
  filter_upwards with p
  rw [extDeriv_extDeriv (hs p.1) (by simp)]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
