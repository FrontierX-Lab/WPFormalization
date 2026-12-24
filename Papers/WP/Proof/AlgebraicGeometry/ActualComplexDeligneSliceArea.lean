import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceGerm

/-! Vertical curvature on a fixed nearby fibre in coordinates from two centres. -/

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
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {l : Fin (n + 1)} {V : Q.Pairs} (m : Hermitian.Metric (line V l))

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ
local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ

theorem read_slice {i : Index Z} {y : Model d} {z : ℂ} {f : Model d × ℂ → Model e}
    (hf : AnalyticAt ℂ f (y, z)) (u v : ℂ) :
    readMetric m i f (y, z) (ver _ u) (ver _ v) =
      readMetric m i (fun w => f (y, w)) z u v := by
  let G (w : ℂ) := (y, w)
  let A := ContinuousLinearMap.inr ℝ (Model d) ℂ
  have hg : HasFDerivAt G A z := by
    simpa [G,A,ContinuousLinearMap.inr] using
      (hasFDerivAt_const (𝕜 := ℝ) y z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have hh := (hf.differentiableAt.restrictScalars ℝ).hasFDerivAt.comp z hg
  change _ = readMetric m i (f ∘ G) z _ _
  rw [readMetric,readMetric,hh.fderiv]
  rfl

theorem slice_area {y : Model d} {z : ℂ} {δ : ℂ → ℂ}
    (hδ : AnalyticAt ℂ δ z) (A B : Form (Model d × ℂ))
    (h : ∀ u v : ℂ, coefficients A (ver _ u) (ver _ v) (y, z) =
      coefficients B (ver _ (fderiv ℝ δ z u)) (ver _ (fderiv ℝ δ z v)) (y, δ z)) :
    coefficients A (ver _ 1) (ver _ Complex.I) (y, z) =
      |(fderiv ℝ δ z).det| * coefficients B (ver _ 1) (ver _ Complex.I) (y, δ z) := by
  rw [h, hδ.differentiableAt.fderiv_restrictScalars ℝ]
  let M := LinearMap.inr ℝ (Model d) ℂ
  let φ := (B (y, δ z)).toAlternatingMap.compLinearMap M
  have hv (u v : ℂ) : φ ![u,v] =
      coefficients B (ver _ u) (ver _ v) (y, δ z) := by
    change B _ (M ∘ ![u,v]) = B _ ![ver _ u,ver _ v]
    congr 1
    funext i
    fin_cases i <;> rfl
  have heq := Density.area φ (fderiv ℂ δ z)
  rw [hv, hv] at heq
  exact heq

theorem read_slice_change {i r : Index Z} {y : Model d} {z : ℂ} {δ : ℂ → ℂ}
    {f g : Model d × ℂ → Model e} (hf : AnalyticAt ℂ f (y, z))
    (hg : AnalyticAt ℂ g (y, δ z)) (hδ : AnalyticAt ℂ δ z)
    (hi : f (y, z) ∈ (Q i).coordinates.domain)
    (hr : g (y, δ z) ∈ (Q r).coordinates.domain)
    (h : ∀ᶠ w in 𝓝 z, Nonempty (Q.curve i (f (y, w)) ⟶ Q.curve r (g (y, δ w))))
    (u v : ℂ) :
    readMetric m i f (y, z) (ver _ u) (ver _ v) =
      readMetric m r g (y, δ z) (ver _ (fderiv ℝ δ z u)) (ver _ (fderiv ℝ δ z v)) := by
  let G (w : ℂ) := (y, w)
  have ha (w : ℂ) : AnalyticAt ℂ G w := analyticAt_const.prod analyticAt_id
  have hf' : AnalyticAt ℂ (f ∘ G) z := hf.comp (ha z)
  have hg' : AnalyticAt ℂ (g ∘ G) (δ z) := hg.comp (ha (δ z))
  obtain ⟨a,ha₁,ha₂,hb,he'⟩ := arrow_germ_total V (i := i) (j := r) hf' (hg'.comp hδ) hi hr h
  rw [read_slice m hf, read_slice m hg]
  exact (read_change m hf' a ha₁ ha₂ hb he' u v).trans (read_comp m hg' hδ u v)

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
