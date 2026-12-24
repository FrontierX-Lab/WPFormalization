import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinOver

/-! A common open neighborhood for both coordinate readings of a local model. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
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

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]

open Extension
open ComplexEtale.Sheet
attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat Sheet.ModelAt.affine Sheet.ModelAt.immersion
variable {T : Scheme.{0}} {F : StableMarkedCurveFamily T g n} {s : Point T}
local notation "p" => F.prestable.projection
local notation "o" => IsLocalRing.closedPoint ℂ

variable {x : Point F.prestable.curve} (M : ModelAt F x)
local notation "X₀" => M.pair.X
local notation "Y₀" => M.pair.Y
local notation "t₀" => M.pair.parameter
local notation "b₀" => M.j ≫ F.prestable.projection
local notation "A₀" => Point M.W

def Admissible (u : A₀) :=
  Tendsto X₀ (around u) (𝓝 (X₀ u)) ∧ Tendsto Y₀ (around u) (𝓝 (Y₀ u)) ∧
  (∀ (f : ℂ → A₀) (a : ℂ), f a = u → AnalyticPoints f a →
    AnalyticAt ℂ (X₀ ∘ f) a ∧ AnalyticAt ℂ (Y₀ ∘ f) a) ∧
  X₀ u * Y₀ u = t₀ (u ≫ b₀) ∧
  (X₀ u ≠ 0 ∨ Y₀ u ≠ 0 → regularAt F M.j u) ∧
  (Smooth (pullback.snd p (u ≫ b₀)) → t₀ (u ≫ b₀) = 0 →
    Y₀ u = 0 ∧ (X₀ u = 0 → retained F M.j u))

structure Window (V : Set (A₀)) : Prop where
  central : V ∈ around M.m
  near : ∀ u ∈ V, V ∈ around u
  good : ∀ u ∈ V, Admissible M u
  sep : ∀ u ∈ V, ∀ v ∈ V, u ≫ b₀ = v ≫ b₀ → X₀ u = X₀ v → Y₀ u = Y₀ v → u = v

theorem window {Q : A₀ → Prop} (h : ∀ᶠ u in around M.m, Q u) :
    ∃ V, Window M V ∧ ∀ u ∈ V, Q u := by
  obtain ⟨V,hV,he⟩ := M.pair.unique
  let T := {u | u ∈ V ∧ Admissible M u ∧ Q u}
  have hT : T ∈ around M.m := Eventually.and hV (M.pair.regular.and h)
  let W := {u : A₀ | T ∈ around u}
  have hw : ∀ u ∈ W, u ∈ T := fun u hu => here (Q := (· ∈ T)) hu
  refine ⟨W,⟨near_near (show ∀ᶠ u in around M.m, u ∈ T from hT),?_,?_,?_⟩,fun u hu => (hw u hu).2.2⟩
  · exact fun u hu => near_near (show ∀ᶠ v in around u, v ∈ T from hu)
  · exact fun _ hu => (hw _ hu).2.1
  exact fun _ hu _ hv => he _ (hw _ hu).1 _ (hw _ hv).1

def axis (b : Bool) : A₀ → ℂ := if b then Y₀ else X₀

theorem axis_mul (b : Bool) (u : A₀) (h : Admissible M u) :
    axis M b u * axis M (!b) u = t₀ (u ≫ b₀) := by
  cases b
  · exact h.2.2.2.1
  exact (mul_comm _ _).trans h.2.2.2.1

theorem same_axis {V : Set (A₀)} (D : Window M V) {b : Bool} {u v : A₀}
    (hu : u ∈ V) (hv : v ∈ V) (hs : u ≫ b₀ = s) (hs' : v ≫ b₀ = s)
    (h : Smooth (pullback.snd p s)) (hb : t₀ s = 0 → b = false)
    (he : axis M b u = axis M b v) : u = v := by
  have ha := D.good u hu
  have ha' := D.good v hv
  have h₁ := axis_mul M b u ha
  have h₂ := axis_mul M b v ha'
  rw [hs] at h₁
  rw [hs',← he] at h₂
  have hh : axis M (!b) u = axis M (!b) v := by
    by_cases hn : t₀ s = 0
    · rw [hb hn]
      have hm := ha.2.2.2.2.2
      have hm' := ha'.2.2.2.2.2
      have hn₀ : Y₀ u = 0 := by subst s; exact (hm h hn).1
      have hn₁ : Y₀ v = 0 := by clear hs; subst s; exact (hm' h hn).1
      exact hn₀.trans hn₁.symm
    exact mul_left_cancel₀ (left_ne_zero_of_mul (h₁.trans_ne hn)) (h₁.trans h₂.symm)
  cases b
  · exact D.sep u hu v hv (hs.trans hs'.symm) he hh
  exact D.sep u hu v hv (hs.trans hs'.symm) hh he

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
