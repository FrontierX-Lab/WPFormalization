import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDisplaySymmetry
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDensityShrink
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyMatch

/-! Continuous extensions and the zero residual condition under an analytic disk change. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

namespace Fibre
namespace System

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

theorem punctured_germ (K : OpenPartialHomeomorph ℂ ℂ) {z : ℂ} (hz : z ∈ K.source)
    (f g : ℂ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hc : ∀ᶠ t in 𝓝 z, K t ≠ 0 → f t = g (K t)) : f =ᶠ[𝓝 z] g ∘ K := by
  filter_upwards [K.open_source.eventually_mem hz,hc.eventually_nhds] with t ht he
  have hn : ∀ᶠ u in 𝓝[≠] t, K u ≠ 0 := by
    by_cases h : K t = 0
    · have hu : ∀ᶠ u in 𝓝[≠] t, u ≠ t := self_mem_nhdsWithin
      filter_upwards [hu,(K.open_source.eventually_mem ht).filter_mono nhdsWithin_le_nhds]
        with u h₁ h₂
      exact fun h₃ => h₁ (K.injOn h₂ ht (h₃.trans h.symm))
    exact ((K.continuousAt ht).eventually_ne h).filter_mono nhdsWithin_le_nhds
  have heq : f =ᶠ[𝓝[≠] t] g ∘ K := by
    filter_upwards [hn,he.filter_mono nhdsWithin_le_nhds] with u hu he' using he' hu
  exact tendsto_nhds_unique ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq)
    ((hg.continuousAt.comp (K.continuousAt ht)).tendsto.mono_left nhdsWithin_le_nhds)

theorem zero_residual {α β : Type} {L : Density.Slice α} {V : Density.Slice β}
    {i : α} {l : β} (K : OpenPartialHomeomorph ℂ ℂ) {z : ℂ} (hz : z ∈ K.source)
    (hK : ∀ t ∈ K.source, DifferentiableAt ℂ K t) (hj : (fderiv ℝ K z).det ≠ 0)
    (he : L.first i =ᶠ[𝓝 z] V.first l ∘ K)
    (hc : L.omega i z = |(fderiv ℝ K z).det| * V.omega l (K z))
    (hr : L.residual i z = 0) : V.residual l (K z) = 0 := by
  rw [Slice.residual,hc,coefficient hK hz (L.smooth i) (V.smooth l) he,← mul_sub] at hr
  exact (mul_eq_zero.mp hr).resolve_left (abs_ne_zero.mpr hj)

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
