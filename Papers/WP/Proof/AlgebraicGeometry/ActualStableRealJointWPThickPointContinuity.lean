import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickPairRadius

/-! Algebraic point families are continuous in the compact trinion. -/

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

theorem point_continuity {W : Scheme.{0}} [IsAffine W] (p : W ⟶ C.prestable.curve)
    {d : ℕ} {x : Model d} {a : Model d → Point W} (ha : AnalyticPoints a x)
    (hg : ∀ᶠ z in 𝓝 x, a z ≫ p ≫ C.prestable.projection = 𝟙 _) :
    ∃ f : Model d → Surface h₃ C, ContinuousAt f x ∧ ∀ᶠ z in 𝓝 x, (f z).point = a z ≫ p := by
  obtain ⟨D,hD⟩ := Patch.exists_at h₃ (forget h₃) C (Collision.dimension_succ h₃)
    (StableReal.atlas h₃) (StableReal.atlas (Collision.stable_succ h₃))
    ⟨a x ≫ p,by rw [Category.assoc]; exact hg.self_of_nhds⟩
  let E := D.disk
  change E.point 0 = a x ≫ p at hD
  have h₁ : a x ≫ p = E.localPoint 0 ≫ E.j ≫ 𝟙 _ := by rw [Category.comp_id]; exact hD.symm
  obtain ⟨T,hT,l,r,b,hl,hb,hb'⟩ := Position.immersed_lift p (𝟙 _) E.j ha
    (Eventually.of_forall fun z => ⟨_,(Category.comp_id _).symm⟩) (E.localPoint 0) h₁
  rw [Category.comp_id] at hl
  let q := fun z => b z ≫ r
  have hq : AnalyticPoints q x := hb.comp r
  have hu : ∀ᶠ z in 𝓝 x, a z ≫ p = q z ≫ E.j := by
    filter_upwards [hb'] with z hz
    rw [← hz,Category.assoc,hl,← Category.assoc]
  have h₀ : q x = E.localPoint 0 := (cancel_mono E.j).mp
    (hu.self_of_nhds.symm.trans hD.symm)
  have hv : ∀ᶠ z in 𝓝 x, q z ≫ E.j ≫ C.prestable.projection = 𝟙 _ := by
    filter_upwards [hu,hg] with z hz hz'
    rw [← Category.assoc,← hz,Category.assoc,hz']
  have hy := E.inside _ (mem_closedBall_self E.pos.le)
  have hr := E.A.recovers hq hv hy h₀
  let t := fun z => Position.axis (E.A.read (q z)) - E.c
  have ht : AnalyticAt ℂ t x :=
    ((Position.axis.analyticAt _).comp (E.A.read_analytic hq)).sub analyticAt_const
  have ht₀ : t x = 0 := by
    unfold t
    rw [h₀,Disk.localPoint,E.A.read_point hy]
    exact add_sub_cancel_left _ _
  have ht' : Tendsto t (𝓝 x) (𝓝 0) := ht₀ ▸ ht.continuousAt
  refine ⟨parametrization h₃ E ∘ t,?_,?_⟩
  · have hp : t x ∈ (diskChart h₃ C E).target := ht₀.symm ▸ mem_ball_self E.pos
    exact ((diskChart h₃ C E).symm.continuousAt hp).comp ht.continuousAt
  filter_upwards [ht'.eventually (ball_mem_nhds _ E.pos),hu,hr] with z hz hz' hv'
  have e : E.coord (t z) = E.A.read (q z) := by
    funext i
    rw [Subsingleton.elim i 0]
    exact add_sub_cancel _ _
  rw [Function.comp_apply,param_point _ _ hz,hz',hv'.2,← e]
  rfl

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
