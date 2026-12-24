import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspLimit

/-! The local comparison principle is unchanged at a complete cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Liouville

open Metric

open Holonomy.Goldman.Periods
variable {d : ℕ} {x : Model d} {f g : Model d × ℂ → ℝ} {z : ℂ}
local notation "Z₀" => (ver (Model d) 1, ver (Model d) Complex.I)

def RegularDensity (f : Model d × ℂ → ℝ) (y : Model d × ℂ) : Prop :=
  ∃ a, (∀ᶠ p in 𝓝 y, RegularMap a p) ∧ f =ᶠ[𝓝 y] poincareLog a

theorem RegularDensity.extension {y : Model d × ℂ} (h : RegularDensity f y) :
    ∃ F, ContDiff ℝ ∞ F ∧ Equation Z₀ (asComplex F) y ∧ F =ᶠ[𝓝 y] f := by
  obtain ⟨a, ha, he⟩ := h
  obtain ⟨F, hf, hg, he'⟩ := map_extension ha
  exact ⟨F, hf, hyperbolic_chart hf (metric_of_chart hg), he'.trans he.symm⟩

def CuspPair (f g : Model d × ℂ → ℝ) (p : Model d × ℂ) : Prop :=
  (RegularDensity f p ∧ RegularDensity g p) ∨
    CompleteCusp (fun w => f (p.1, w)) p.2 ∧ CompleteCusp (fun w => g (p.1, w)) p.2

namespace CuspPair

theorem flip {y : Model d × ℂ} (h : CuspPair f g y) : CuspPair g f y :=
  h.imp And.symm And.symm

theorem continuous_sub (h : CuspPair f g (x, z)) :
    ContinuousAt (fun w => f (x, w) - g (x, w)) z := by
  rcases h with ⟨hf, hg⟩ | ⟨hf, hg⟩
  · obtain ⟨F, hF, _, he⟩ := hf.extension
    obtain ⟨G, hG, _, he'⟩ := hg.extension
    have hu := (hF.continuous.continuousAt.congr_of_eventuallyEq he.symm).sub
      (hG.continuous.continuousAt.congr_of_eventuallyEq he'.symm)
    exact hu.comp (continuousAt_const.prodMk continuousAt_id)
  exact hf.continuous_sub hg

theorem minimum (h : CuspPair f g (x, z))
    (hm : ∀ᶠ w in 𝓝 z, f (x, z) - g (x, z) ≤ f (x, w) - g (x, w)) :
    0 ≤ f (x, z) - g (x, z) := by
  rcases h with ⟨hf, hg⟩ | ⟨hf, hg⟩
  · obtain ⟨F, hF, h₁, he⟩ := hf.extension
    obtain ⟨G, hG, h₂, he'⟩ := hg.extension
    rw [← he.self_of_nhds, ← he'.self_of_nhds]
    apply fibre_minimum hF hG h₁ h₂
    have ht : Tendsto (fun z => (x, z)) (𝓝 z) (𝓝 (x, z)) :=
      (continuous_const.prodMk continuous_id).tendsto _
    filter_upwards [hm, ht.eventually he, ht.eventually he'] with w hw hfw hgw
    rw [he.self_of_nhds, he'.self_of_nhds, hfw, hgw]
    exact hw
  have he : f (x, z) = 0 := hf.1
  have he' : g (x, z) = 0 := hg.1
  rw [he, he', sub_zero]

end CuspPair

end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
