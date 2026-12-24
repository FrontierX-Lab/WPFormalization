import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickAway

/-! Uniform exclusion of old labels on a neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

open Surface
variable (U : UniformizesCurves hr)


local notation "Q" => source hr


open WP.Geometry.Prestable WP.Geometry.SectionConormal Tail
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
variable {h : 2 < 2 * 0 + n} (V₀ : UniformizesCurves h)
    (C : StableMarkedCurveFamily k₀ 0 3) [Smooth C.prestable.projection]
    (s : unit k₀ ≅ markedCotangent C 0) (M : SourceMetric h)

local notation "Q₀" => source h
local notation "I₀" => Index (families (stable_succ h))
local notation "d₊" => WP.dimension 0 (n + 1)

open Sphere Metric WP.Geometry.ComponentStability
open scoped Manifold

variable (R : StableMarkedCurveFamily k₀ 0 n) [Smooth R.prestable.projection]


open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
local notation "U₃" => genusZero_uniformizes h₃
local notation "Δ₀" => linearGroup (markedImage (Classical.choose ((U₃) C)))
local notation "J₃" => develop h₃ (U₃) C
local notation "L₀" => loc h₃ C false

theorem exclude {X : Type} [TopologicalSpace X] {x : X}
    (f : X → Surface h₃ C) (a : Fin n → X → Surface h₃ C)
    (hf : ContinuousAt f x) (ha : ∀ i, ContinuousAt (a i) x)
    (ho : ∀ j, f x ≠ Surface.marked h₃ j) (hs : ∀ i, f x ≠ a i x) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ z ∈ ball (read h₃ C false (f y)) r,
      ∀ j, (L₀) z ≠ a j y := by
  have h₀ : f x ≠ loc h₃ C true 0 := by rw [loc_infty]; exact ho _
  obtain ⟨u,hu⟩ := (loc_range h₃ C false (f x)).mpr h₀
  have hd : ContinuousAt (read h₃ C false) (f x) := by
    rw [hu]
    exact (read_analytic _ _ _ _).continuousAt
  have h' : ContinuousAt ((read h₃ C false ∘ f) ∘ Prod.snd) ((0 : ℂ),x) :=
    (hd.comp hf).comp continuousAt_snd
  have hv : ContinuousAt (fun p : ℂ × X => (L₀) (p.1 + read h₃ C false (f p.2))) (0,x) :=
    ((loc_analytic _ _ _).continuous.continuousAt.comp
      (continuousAt_fst.add h'))
  have he : ∀ᶠ p : ℂ × X in 𝓝 (0,x),
      ∀ j, (L₀) (p.1 + read h₃ C false (f p.2)) ≠ a j p.2 := by
    apply eventually_all.mpr
    intro j
    have hj : ContinuousAt (a j ∘ Prod.snd) ((0 : ℂ),x) := (ha j).comp continuousAt_snd
    apply (hv.ne_iff_eventually_ne hj).mp
    change (L₀) (0 + read h₃ C false (f x)) ≠ a j x
    rw [zero_add,hu,read_loc,← hu]
    exact hs j
  obtain ⟨A,hU,T,hV,hUV⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r,hr,?_⟩
  filter_upwards [hV] with y hy z hz j
  let w := read h₃ C false (f y)
  have h₁ : z - w ∈ A := hr' (mem_ball_zero_iff.mpr
    (by rw [← dist_eq_norm]; exact hz))
  have h₂ : (L₀) (z - w + w) ≠ a j y :=
    hUV (show (z - w,y) ∈ A ×ˢ T from ⟨h₁,hy⟩) j
  rwa [sub_add_cancel] at h₂

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
