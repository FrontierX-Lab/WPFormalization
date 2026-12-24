import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskMixedHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskIsomorphicHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskTransportWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkIsolatedGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowIsolatedGauge

/-! Omit both chart centres in comparing continuous functions on a disk overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace System

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {j : Index Y} {x : Model d}
    {j' : Index Y} {x' : Model d}
    (S : System F (P.curve j x)) (T : System F (P.curve j' x'))
    (α : P.curve j' x' ⟶ P.curve j x) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    (hx' : x' ∈ (P j').coordinates.domain)
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection] [Smooth (P.curve j' x').prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density
local notation "U" => System.familyCover S R hx he hY hZ
local notation "W" => System.familyCover T R hx' he hY hZ
local notation "D" i => System.disk S i
local notation "E" i => System.disk T i
local notation "M" => System.along α T
local notation "δ" i:max j:max => Disk.change (Disk.small (D i)) (Disk.small (System.disk (M) j))


theorem punctured_values (K : OpenPartialHomeomorph ℂ ℂ) {z : ℂ} (hz : z ∈ K.source)
    (f g : ℂ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hc : ∀ t ∈ K.source, t ≠ 0 → K t ≠ 0 → f t = g (K t)) : f z = g (K z) := by
  have ht := K.continuousAt hz
  have hs : ∀ᶠ t in 𝓝[≠] z, t ∈ K.source :=
    (K.open_source.eventually_mem hz).filter_mono nhdsWithin_le_nhds
  have h₀ : ∀ᶠ t in 𝓝[≠] z, t ≠ z := self_mem_nhdsWithin
  have h₁ : ∀ᶠ t in 𝓝[≠] z, t ≠ 0 := by
    by_cases he : z = 0
    · simpa only [he] using h₀
    exact (eventually_ne_nhds he).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ t in 𝓝[≠] z, K t ≠ 0 := by
    by_cases he : K z = 0
    · filter_upwards [hs,h₀] with t ht' hu
      exact fun h => hu (K.injOn ht' hz (h.trans he.symm))
    exact (ht.eventually_ne he).filter_mono nhdsWithin_le_nhds
  have he : f =ᶠ[𝓝[≠] z] g ∘ K := by
    filter_upwards [hs,h₁,h₂] with t ht' h h' using hc t ht' h h'
  exact tendsto_nhds_unique ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    ((hg.continuousAt.comp ht).tendsto.mono_left nhdsWithin_le_nhds)

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
