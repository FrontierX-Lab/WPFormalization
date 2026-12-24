import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinBandRing

/-! The larger of the two nodal axes covers each point of the inner collar. -/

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

variable {R} (H : Over R F s) (V : Set (Point M.W)) (b : Bool) (r : ℝ)

variable {V r} {K : Set (source hr).Orbits}

theorem choose_axis (D : Window M V) (a : Surface hr R)
    (ha : ∀ i, a ≠ Surface.marked hr i) {u : A₀} (hu : inside M V r u)
    (he : u ≫ M.j = a.point ≫ H.u) :
    ∃ b : Bool, (t₀ s = 0 → b = false) ∧ axis M b u ≠ 0 ∧
      ‖axis M b u‖ ≤ r ∧ ‖axis M (!b) u‖ ≤ ‖axis M b u‖ := by
  have h := D.good u hu.1
  have hs := on_base M H he
  have h₀ : X₀ u * Y₀ u = t₀ s := h.2.2.2.1.trans (congrArg _ hs)
  by_cases ht : t₀ s = 0
  · have hh := h.2.2.2.2.2
    have hp := H.smooth
    subst s
    obtain ⟨hy,hx⟩ := hh hp ht
    refine ⟨false,fun _ => rfl,?_,hu.2.1.le,?_⟩
    · intro hn
      obtain ⟨i,hi⟩ := hx hn
      exact ha i (H.injective (he.symm.trans (hi.trans (H.mark i).symm)))
    change ‖Y₀ u‖ ≤ ‖X₀ u‖
    rw [hy,norm_zero]
    exact norm_nonneg _
  rcases le_total ‖Y₀ u‖ ‖X₀ u‖ with h' | h'
  · exact ⟨false,fun _ => rfl,left_ne_zero_of_mul (h₀.trans_ne ht),hu.2.1.le,h'⟩
  exact ⟨true,fun h' => (ht h').elim,right_ne_zero_of_mul (h₀.trans_ne ht),hu.2.2.le,h'⟩

theorem band_reaches (D : Window M V) (hd : 0 < r)
    (h : Filled M V r s) (hg : Borders μ M H V r K)
    (a : Surface hr R) (ha : ∀ i, a ≠ Surface.marked hr i)
    {u : A₀} (hu : inside M V r u) (he : u ≫ M.j = a.point ≫ H.u) :
    ∃ b, reaches μ R (band M H V b r hr) K a := by
  obtain ⟨b,hb,hn,h₁,h₂⟩ := choose_axis M H D a ha hu he
  obtain ⟨h₃,h₄⟩ := band_ring μ M H D hb hd h hg
  refine ⟨b,r,t₀ s,h₃,h₄,_,hn,h₁,?_,(realize M H D hb hu.1 he).1⟩
  have he' := axis_mul M b u (D.good u hu.1)
  rw [on_base M H he] at he'
  rwa [← he',mul_div_cancel_left₀ _ hn]

variable {t : Point T} [Fintype (Special F t)]

theorem covered_bands (A : ∀ x : Special F t, ModelAt F x.val)
    (V : ∀ x, Set (Point (A x).W)) (r : Special F t → ℝ)
    (D : ∀ x, Window (A x) (V x)) (hd : ∀ x, 0 < r x)
    (h : ∀ x, Filled (A x) (V x) (r x) s)
    (hg : ∀ x, Borders μ (A x) H (V x) (r x) K)
    (hc : ∀ a : Surface hr R, site R a ∉ K → ∃ x u,
      inside (A x) (V x) (r x) u ∧ u ≫ (A x).j = a.point ≫ H.u) :
    Covered μ R K (Fintype.card (Special F t × Bool)) := by
  let E (i : Special F t × Bool) := band (A i.1) H (V i.1) i.2 (r i.1) hr
  refine ⟨_,inferInstance,E,le_rfl,?_⟩
  intro a ha h₀
  obtain ⟨x,u,hu,he⟩ := hc a h₀
  obtain ⟨b,hb⟩ := band_reaches μ (A x) H (D x) (hd x) (h x) (hg x) a ha hu he
  exact ⟨(x,b),hb⟩

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
