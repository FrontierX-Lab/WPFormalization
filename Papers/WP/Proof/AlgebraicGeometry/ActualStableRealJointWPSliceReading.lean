import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyTermArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneVariationDensity

/-! Comparison of logarithmic readings on one fibre with distinct base centres. -/

noncomputable section
set_option autoImplicit false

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
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ
local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ

local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))


variable {V : Q.Pairs} (m m' : Hermitian.Metric (line V 0))
local notation "Total" => Model d × ℂ

theorem slice_ratio {i r : Index Z} {y : Model d} {z : ℂ} {δ : ℂ → ℂ}
    {f g : Total → Model e} (hf : AnalyticAt ℂ f (y, z))
    (hg : AnalyticAt ℂ g (y, δ z)) (hδ : AnalyticAt ℂ δ z)
    (hi : f (y, z) ∈ (Q i).coordinates.domain)
    (hr : g (y, δ z) ∈ (Q r).coordinates.domain)
    (h : ∀ᶠ w in 𝓝 z, Nonempty (Q.curve i (f (y, w)) ⟶ Q.curve r (g (y, δ w)))) :
    logMetric m' i (f (y, z)) - logMetric m i (f (y, z)) =
      logMetric m' r (g (y, δ z)) - logMetric m r (g (y, δ z)) := by
  let G (w : ℂ) := (y, w)
  have ha (w : ℂ) : AnalyticAt ℂ G w := analyticAt_const.prod analyticAt_id
  have hf' : AnalyticAt ℂ (f ∘ G) z := hf.comp (ha z)
  have hg' : AnalyticAt ℂ (g ∘ G) (δ z) := hg.comp (ha (δ z))
  obtain ⟨a,ha₁,ha₂,hb,he'⟩ := arrow_germ_total V (i := i) (j := r) hf' (hg'.comp hδ) hi hr h
  subst i r
  let t := f (y, z)
  change t ∈ a.branch.change.source at hb
  have hh : a.branch.change t = g (y, δ z) := he'.self_of_nhds
  have hv (b : Hermitian.Metric (line V 0)) :
      b.normSq a.i t = Complex.normSq ((line V 0).changeFrame a t) *
        b.normSq a.j (a.branch.change t) := b.compatible a _ hb
  unfold logMetric
  rw [← hh, hv, hv, Real.log_mul
    ((Complex.normSq_pos.mpr ((line V 0).nonzero _ t hb)).ne')
    (m'.positive _ _ (a.branch.target (a.branch.change.map_source hb))).ne',
    Real.log_mul ((Complex.normSq_pos.mpr ((line V 0).nonzero _ t hb)).ne')
      (m.positive _ _ (a.branch.target (a.branch.change.map_source hb))).ne']
  ring

theorem slice_vertical {i : Index Z} {y : Model d} {z : ℂ} {δ : ℂ → ℂ}
    {f : Total → Model e} (hf : AnalyticAt ℂ f (y, z))
    (hi : f (y, z) ∈ (Q i).coordinates.domain) (hd : AnalyticAt ℂ δ z)
    (hy : y ∈ (P j).coordinates.domain) [Smooth (P.curve j y).prestable.projection]
    (T : System F (P.curve j y)) (l : Fin T.size)
    (ht : δ z ∈ closedBall (0 : ℂ) (T.disk l).r)
    (h : ∀ᶠ w in 𝓝 z, Nonempty (Q.curve i (f (y, w)) ⟶
      Q.curve (T.patch l).i ((T.patch l).sheet R hy he hY hZ (y, δ w)))) :
    readMetric m i f (y, z) (ver _ 1) (ver _ Complex.I) =
      |(fderiv ℝ δ z).det| * T.verticalReading R hy he hY hZ m l (δ z) := by
  obtain ⟨A, ha⟩ := T.nearby_curvature R hy he hY hZ m
  rw [FamilyTerm.read_area ha hf hi hd ht h]
  exact congrArg (_ * ·) (ha.reading T R hy he hY hZ m l _ ht (ver _ 1) (ver _ Complex.I))

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
