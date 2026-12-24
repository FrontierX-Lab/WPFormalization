import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendCap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCompactFlux

/-! Read the compact angular integral at every cut level in the same charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows MeasureTheory WP.External Weak

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

def levelCapFactor (b ε δ : ℝ) (l : b₀) (y : V) :=
  ((V₀).normalized S₀ l).realWeight y *
    localizedMass (K.N.metrics.curvature 0 (i₀ l) y)
      ((b / a) • K.capCurv ε (i₀ l) y) ((b / a) • K.capCurv δ (i₀ l) y)

theorem level_cap_factors (b ε δ : ℝ) :
    (∀ l, Integrable (K.levelCapFactor b ε δ l)) ∧
    (∑ l, ∫ y, K.levelCapFactor b ε δ l y) =
      ∑ u : Fin (d₀ + 1), ∑ v : Fin (d₀ + 1), radialWeight u v *
        capVolume hr t 0 ((node u * (b / a) + node v * (b / a)) * a) := by
  have h := double_average (radialWeight (d := d₀))
    (fun u v => K.doubleSample ε δ (node u * (b / a)) (node v * (b / a)))
    (fun u v => (K.sample_cap ε δ _ _).1)
  have he (l : b₀) : K.levelCapFactor b ε δ l = fun y =>
      ∑ u : Fin (d₀ + 1), ∑ v : Fin (d₀ + 1), radialWeight u v *
        K.doubleSample ε δ (node u * (b / a)) (node v * (b / a)) l y := by
    funext y
    simp only [levelCapFactor, localizedMass, Finset.mul_sum, doubleSample, smul_smul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [mul_left_comm]
  simp_rw [he]
  simpa only [fun u v => (K.sample_cap ε δ u v).2] using h

theorem level_cap_mass (b ε δ : ℝ) :
    (∑ l, ∫ y, K.levelCapFactor b ε δ l y) = capVolume hr t 0 b - capVolume hr t 0 0 := by
  rw [(K.level_cap_factors b ε δ).2, ← (K.level_cap_factors b ε ε).2]
  have he (l : b₀) : K.levelCapFactor b ε ε l = fun y =>
      K.doubleSample ε ε (b / a) 0 l y - K.doubleSample ε ε 0 0 l y := by
    funext y
    simp only [levelCapFactor, radial_endpoint, doubleSample, zero_smul, add_zero, mul_sub]
  obtain ⟨h₀, h₁⟩ := K.sample_cap ε ε 0 0
  obtain ⟨h₂, h₃⟩ := K.sample_cap ε ε (b / a) 0
  simp_rw [he, fun l => integral_sub (h₂ l) (h₀ l)]
  rw [Finset.sum_sub_distrib, h₃, h₁, add_zero, add_zero, zero_mul,
    div_mul_cancel₀ _ K.positive.ne']

def levelCapFlux (b ε δ : ℝ) (l : b₀) (y : V) :=
  ((V₀).normalized S₀ l).realWeight y *
    flux (K.N.metrics.curvature 0 (i₀ l) y)
      ((b / a) • K.capCurv ε (i₀ l) y) ((b / a) • K.outerAngle ε (i₀ l) y)
      (fderiv ℝ (K.radialCut δ (i₀ l)) y)

theorem level_cap_flux_ae (b : ℝ) {ε δ : ℝ} (hd : 0 < δ) (he : 2 * δ ≤ ε) (l : b₀) :
    K.levelCapFlux b ε δ l =ᵐ[volume] fun y =>
      K.radialTail δ (i₀ l) y * K.levelCapFactor b ε ε l y - K.levelCapFactor b ε δ l y := by
  filter_upwards [section_nonzero_ae hr t (i₀ l)] with y hs
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simp only [levelCapFlux, levelCapFactor, hw, zero_mul, mul_zero, sub_zero]
  have hx : y ∈ (Y₀).chart (i₀ l) :=
    ((V₀).normalized S₀ l).inside (((V₀).normalized S₀ l).supported _ hw)
  have hh (η : Alt d₀ 1) (ξ : V →L[ℝ] ℝ) :
      (b / a) • realModelOneWedge ξ η = realModelOneWedge ξ ((b / a) • η) := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp [realModelOneWedge_apply, mul_left_comm, mul_add]
  rw [levelCapFlux, levelCapFactor, levelCapFactor, radialTail, Set.indicator_of_mem hx,
    K.radial_curvature hd he hx (hs hx), smul_sub, smul_comm (b / a), hh,
    localized_split, radial_endpoint]
  ring

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
