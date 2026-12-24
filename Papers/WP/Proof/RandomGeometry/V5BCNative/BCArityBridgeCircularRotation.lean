import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityWeakLimit
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Order.ProjIcc

/-! Continuous cyclic rotation of the actual finite and limiting arity interpolation paths. -/

noncomputable section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)
private abbrev Circle := AddCircle (1 : ℝ)

private def t₀ : ArityTime := ⟨0, le_rfl, zero_le_one⟩
private def t₁ : ArityTime := ⟨1, zero_le_one, le_rfl⟩
private def clamp : ℝ → ArityTime := projIcc 0 1 zero_le_one

private local instance positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Remove the affine endpoint displacement before taking cyclic starts. -/
def actualArityBridgeEndpointCentered (x : ArityPath) : ArityPath :=
  ⟨fun t => x t - ((1 - (t : ℝ)) * x t₀ + (t : ℝ) * x t₁),
    x.continuous.sub
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const))⟩

private theorem centered_zero (x : ArityPath) : actualArityBridgeEndpointCentered x t₀ = 0 := by
  simp [actualArityBridgeEndpointCentered, t₀]

private theorem centered_one (x : ArityPath) : actualArityBridgeEndpointCentered x t₁ = 0 := by
  simp [actualArityBridgeEndpointCentered, t₁]

private theorem centered_lipschitz_at (x y : ArityPath) (t : ArityTime) :
    dist (actualArityBridgeEndpointCentered x t) (actualArityBridgeEndpointCentered y t) ≤
      2 * dist x y := by
  have h0 := ContinuousMap.dist_apply_le_dist (f := x) (g := y) t₀
  have h1 := ContinuousMap.dist_apply_le_dist (f := x) (g := y) t₁
  have ht := ContinuousMap.dist_apply_le_dist (f := x) (g := y) t
  rw [Real.dist_eq] at h0 h1 ht ⊢
  change |x t - ((1 - (t : ℝ)) * x t₀ + (t : ℝ) * x t₁) -
    (y t - ((1 - (t : ℝ)) * y t₀ + (t : ℝ) * y t₁))| ≤ _
  let a := 1 - (t : ℝ)
  let b := (t : ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr t.2.2
  have hb : 0 ≤ b := t.2.1
  change |x t - (a * x t₀ + b * x t₁) - (y t - (a * y t₀ + b * y t₁))| ≤ _
  calc
    _ = |(x t - y t) - (a * (x t₀ - y t₀) + b * (x t₁ - y t₁))| := by congr 1; ring
    _ ≤ |x t - y t| + |a * (x t₀ - y t₀) + b * (x t₁ - y t₁)| := abs_sub _ _
    _ ≤ dist x y + (|a * (x t₀ - y t₀)| + |b * (x t₁ - y t₁)|) :=
      add_le_add ht (abs_add_le _ _)
    _ ≤ dist x y + (a * dist x y + b * dist x y) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add_right
        (add_le_add (mul_le_mul_of_nonneg_left h0 ha) (mul_le_mul_of_nonneg_left h1 hb)) _
    _ = _ := by dsimp [a, b]; ring

/-- The centered original interpolation descends to a genuine continuous function on the circle. -/
def actualArityBridgePeriodic (x : ArityPath) : C(Circle, ℝ) :=
  ⟨AddCircle.liftIco 1 0 (actualArityBridgeEndpointCentered x ∘ clamp), by
    apply AddCircle.liftIco_zero_continuous
    · have h0 : clamp 0 = t₀ := Subtype.ext (by simp [clamp, t₀])
      have h1 : clamp 1 = t₁ := Subtype.ext (by simp [clamp, t₁])
      simp [h0, h1, centered_zero, centered_one]
    · exact ((actualArityBridgeEndpointCentered x).continuous.comp
        continuous_projIcc).continuousOn⟩

theorem actualArityBridgePeriodic_apply (x : ArityPath) (t : ArityTime) :
    actualArityBridgePeriodic x (t : ℝ) = actualArityBridgeEndpointCentered x t := by
  by_cases ht : (t : ℝ) = 1
  · have h : t = t₁ := Subtype.ext ht
    subst t
    have hq : ((t₁ : ℝ) : Circle) = ((t₀ : ℝ) : Circle) := by
      change ((1 : ℝ) : Circle) = ((0 : ℝ) : Circle)
      rw [AddCircle.coe_period, AddCircle.coe_zero]
    rw [hq, centered_one]
    change AddCircle.liftIco 1 0 (actualArityBridgeEndpointCentered x ∘ clamp) ↑(0 : ℝ) = 0
    rw [AddCircle.liftIco_zero_coe_apply (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)]
    change actualArityBridgeEndpointCentered x (clamp 0) = 0
    have h0 : clamp 0 = t₀ := Subtype.ext (by simp [clamp, t₀])
    rw [h0, centered_zero]
  · change AddCircle.liftIco 1 0 (actualArityBridgeEndpointCentered x ∘ clamp) ↑(t : ℝ) = _
    rw [AddCircle.liftIco_zero_coe_apply ⟨t.2.1, t.2.2.lt_of_ne ht⟩]
    change actualArityBridgeEndpointCentered x (clamp t) = _
    rw [show clamp t = t from projIcc_of_mem zero_le_one t.2]

theorem continuous_actualArityBridgePeriodic : Continuous actualArityBridgePeriodic := by
  apply (LipschitzWith.of_dist_le_mul (K := 2) ?_).continuous
  intro x y
  apply (ContinuousMap.dist_le (by positivity)).2
  intro u
  let z := AddCircle.equivIco (1 : ℝ) 0 u
  let t : ArityTime := ⟨z, z.2.1, by simpa only [zero_add] using z.2.2.le⟩
  have hU : ((t : ℝ) : Circle) = u := AddCircle.coe_equivIco
  rw [← hU, actualArityBridgePeriodic_apply, actualArityBridgePeriodic_apply]
  exact centered_lipschitz_at x y t

private theorem continuous_time_circle : Continuous (fun t : ArityTime => ((t : ℝ) : Circle)) :=
  (AddCircle.continuous_mk' 1).comp continuous_subtype_val

/-- Shift a unit-time traversal to its cyclic start and set its new initial height to zero. -/
def actualArityBridgeCircularRotation (x : ArityPath) (u : Circle) : ArityPath :=
  ⟨fun t => actualArityBridgePeriodic x (u + (t : ℝ)) - actualArityBridgePeriodic x u,
    ((actualArityBridgePeriodic x).continuous.comp
      (continuous_const.add continuous_time_circle)).sub continuous_const⟩

theorem continuous_actualArityBridgeCircularRotation :
    Continuous (Function.uncurry actualArityBridgeCircularRotation) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ArityPath × Circle) × ArityTime =>
    actualArityBridgePeriodic p.1.1 (p.1.2 + (p.2 : ℝ)) -
      actualArityBridgePeriodic p.1.1 p.1.2)
  have hP : Continuous (fun p : (ArityPath × Circle) × ArityTime =>
      actualArityBridgePeriodic p.1.1) :=
    continuous_actualArityBridgePeriodic.comp (continuous_fst.comp continuous_fst)
  have hU : Continuous (fun p : (ArityPath × Circle) × ArityTime => p.1.2) :=
    continuous_snd.comp continuous_fst
  have hT : Continuous (fun p : (ArityPath × Circle) × ArityTime => ((p.2 : ℝ) : Circle)) :=
    continuous_time_circle.comp continuous_snd
  exact (continuous_eval.comp (hP.prodMk (hU.add hT))).sub
    (continuous_eval.comp (hP.prodMk hU))

/-- Both ends of the cyclic traversal are the same genuine zero-height base point. -/
theorem actualArityBridgeCircularRotation_endpoints (x : ArityPath) (u : Circle) :
    actualArityBridgeCircularRotation x u t₀ = 0 ∧
      actualArityBridgeCircularRotation x u t₁ = 0 := by
  simp [actualArityBridgeCircularRotation, t₀, t₁, AddCircle.coe_period]

end WP.V5.Brownian.BC.OrdinaryOffspring
