import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPositionCompact

/-! Separate simultaneous collars by the Hausdorff property of affine lifts. -/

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

variable {t : Point T} (A : ∀ x : Special F t, ModelAt F x.val) [Finite (Special F t)]

omit [Finite (Special F t)] in
theorem separate [IsAffine T] (x y : Special F t) (hn : x ≠ y) :
    ∀ᶠ u in around (A x).m ×ˢ around (A y).m,
      u.1 ≫ (A x).j ≠ u.2 ≫ (A y).j := by
  apply le_principal_iff.mp
  apply le_iff_ultrafilter.mpr
  intro l hl
  apply le_principal_iff.mpr
  by_contra h
  have hh := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)
  have ht : Tendsto id l (around (A x).m ×ˢ around (A y).m) := tendsto_id.mono_left hl
  have he := Brody.separated (p) (A x).j (A y).j (tendsto_around.mp ht.fst)
    (tendsto_around.mp ht.snd) (hh.mono fun _ h' => not_not.mp h')
  exact hn (Subtype.ext ((A x).center.symm.trans (he.trans (A y).center)))

def Excludes (x : Special F t) (V : Set (Point (A x).W)) :=
  ∀ y : Special F t, x ≠ y → ∀ᶠ v in around (A y).m, ∀ u ∈ V,
    u ≫ (A x).j ≠ v ≫ (A y).j

theorem separate_window [IsAffine T] (x : Special F t) {W : Set (Point (A x).W)}
    (hW : W ∈ around (A x).m) :
    ∃ V, Window (A x) V ∧ V ⊆ W ∧ Excludes A x V := by
  have sep (y : Special F t) :
      ∃ U ∈ around (A x).m, x ≠ y → ∀ᶠ v in around (A y).m, ∀ u ∈ U,
        u ≫ (A x).j ≠ v ≫ (A y).j := by
    by_cases hn : x = y
    · exact ⟨_,univ_mem,fun h' => (h' hn).elim⟩
    obtain ⟨U,hU,B,hB,h⟩ := eventually_prod_iff.mp (separate A x y hn)
    exact ⟨_,hU,fun _ => hB.mono fun _ hb _ hu => h hu hb⟩
  choose U hU h using sep
  obtain ⟨V,hV,h'⟩ := window (A x)
    (show ∀ᶠ u in around (A x).m, u ∈ W ∧ ∀ y, u ∈ U y from
      Eventually.and hW (eventually_all.mpr hU))
  exact ⟨V,hV,fun u hu => (h' u hu).1,
    fun y hn => (h y hn).mono fun _ hv u hu => hv u ((h' u hu).2 y)⟩

omit [Finite (Special F t)] in
theorem inside_near (x : Special F t) {V : Set (Point (A x).W)} (h : Window (A x) V)
    {r : ℝ} (hr' : 0 < r) : ∀ᶠ u in around (A x).m, inside (A x) V r u := by
  have h₀ := h.good (A x).m (here (Q := (· ∈ V)) h.central)
  have hx := h₀.1
  have hy := h₀.2.1
  rw [(A x).pair.left] at hx
  rw [(A x).pair.right] at hy
  filter_upwards [h.central,hx.eventually (ball_mem_nhds _ hr'),
    hy.eventually (ball_mem_nhds _ hr')] with u hu h₁ h₂
  exact ⟨hu,mem_ball_zero_iff.mp h₁,mem_ball_zero_iff.mp h₂⟩

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
