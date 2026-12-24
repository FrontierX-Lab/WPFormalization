module

import Vendor.Uniformization.Surface.Dichotomy
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Liouville

/-! Uniformization stated on actual complex one-dimensional manifolds.
Complex-smooth diffeomorphisms are biholomorphisms here; no real-smooth
or merely topological equivalence is substituted. The Green-type criterion
remains separate because actual manifold Green kernels are not yet defined. -/

@[expose] public section
noncomputable section
open scoped Manifold ContDiff
namespace WP.V5.Local

/- The vendor proofs import definitionally equal typeclass instances.
Preserve the instance expressions used by the frozen declaration types. -/

attribute [-instance] instCommCStarAlgebraComplex TopCat.of.chartedSpace in
/-- The usual open unit disc with its inherited complex-manifold charts. -/
def unitDisc : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

attribute [-instance] instCommCStarAlgebraComplex TopCat.of.chartedSpace in
/-- The uniformization part of the classical input, with its genuine manifold
and countability hypotheses. No actual WP cusp filling is constructed here. -/
theorem simply_connected_uniformization
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ∞ M]
    [SimplyConnectedSpace M] [NoncompactSpace M] :
    Nonempty (M ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ℂ) ∨
      Nonempty (M ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ unitDisc) := by
  letI : IsManifold 𝓘(ℂ, ℂ) 1 M :=
    IsManifold.of_le (show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by simp)
  have hM : ¬ CompactSpace M := not_compactSpace_iff.mpr inferInstance
  rcases Uniformization.uniformization_of_key (X := M) hM with hPlane | hHalfPlane
  · exact Or.inl hPlane
  · obtain ⟨e⟩ := hHalfPlane
    obtain ⟨d⟩ : Nonempty (unitDisc ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ UpperHalfPlane) :=
      Uniformization.unit_ball_complex_diffeo_upperHalfPlane
    exact Or.inr ⟨e.trans d.symm⟩

attribute [-instance] instCommCStarAlgebraComplex TopCat.of.chartedSpace in
/-- The two noncompact uniformization models have distinct conformal types. -/
theorem plane_not_biholomorphic_disc :
    ¬ Nonempty (ℂ ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ unitDisc) := by
  rintro ⟨e⟩
  let f : ℂ → ℂ := Subtype.val ∘ e
  have hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ f := contMDiff_subtype_val.comp e.contMDiff
  have hDiff : Differentiable ℂ f := hs.contDiff.differentiable (by simp)
  have hBound : Bornology.IsBounded (Set.range f) :=
    Metric.isBounded_ball.subset (by rintro _ ⟨z, rfl⟩; exact (e z).property)
  exact zero_ne_one (e.injective (Subtype.ext (hDiff.apply_eq_apply_of_bounded hBound 0 1)))

end WP.V5.Local
