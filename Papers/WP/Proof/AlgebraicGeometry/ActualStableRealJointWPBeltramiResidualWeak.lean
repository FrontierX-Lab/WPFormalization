import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiResidualEnergy

/-! The reflected residual solves the weak normalized equation. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

local notation "𝔻₀" => ball (0 : ℂ) 1

def diskSolution (H : ℂ → ℂ) (μ : Coeff) (r : ℝ) : Prop :=
    (∀ᵐ z, z ∈ 𝔻₀ → dbar H z = μ z * dz H z) ∧
    H 0 = 0 ∧ (∀ z ∈ 𝔻₀, ContDiffAt ℝ 1 H z) ∧
    (∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ H z) ∧
    deriv H 0 ≠ 0 ∧ (∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ z : ↥𝔻₀, H z.val = (u z).val)

def planeField (f : ℂ → ℂ) : Plane := by
  classical
  exact if h : MemLp f 2 volume then h.toLp _ else 0

theorem planeField_ae {f : ℂ → ℂ} (h : MemLp f 2 volume) : planeField f =ᵐ[volume] f := by
  rw [planeField, dite_eq_left h]
  exact h.coeFn_toLp

def front (H : ℂ → ℂ) : Plane := planeField (dz (residual H))
def back (H : ℂ → ℂ) : Plane := planeField (dbar (residual H))

theorem residual_weak {H : ℂ → ℂ} {μ : Coeff} {r : ℝ} (hr : 0 < r)
    (hn : ‖μ‖ < 1 / 2) (h : diskSolution H μ r) :
    ((front H =ᵐ[volume] dz (residual H)) ∧ (back H =ᵐ[volume] dbar (residual H))) ∧
    (∀ v : Test, ⟪hol v, front H⟫_ℂ = ⟪anti v, back H⟫_ℂ) ∧
    (∀ᵐ z, back H z = reflect μ z * (2 + front H z)) := by
  obtain ⟨he, h₀, hs, hd, hn', u, hu⟩ := h
  have ha : AnalyticAt ℂ H 0 :=
    (show DifferentiableOn ℂ H (ball 0 r) from
      fun z hz => (hd z hz).differentiableWithinAt).analyticAt (ball_mem_nhds _ hr)
  obtain ⟨hp, hq⟩ := residual_energy hu h₀ hs hn he ha hn'
  have h₁ : front H =ᵐ[volume] dz (residual H) := planeField_ae hp
  have h₂ : back H =ᵐ[volume] dbar (residual H) := planeField_ae hq
  refine ⟨⟨h₁, h₂⟩, weak_compatible (residual_smooth hu h₀ hs)
    (residual_matches hu h₀) (residual_locally hu h₀ hs) h₁ h₂, ?_⟩
  filter_upwards [h₁, h₂, ae_norm_ne 1, double_equation hu h₀ hs he] with z hf hb hz hk
  obtain ⟨h₃, h₄⟩ := residual_derivative
    ((double_smooth hu h₀ hs z hz).differentiableAt one_ne_zero)
  rw [hf, hb, h₃, h₄, hk]
  ring

end WP.Analysis.PlanarRegularity.Beltrami
