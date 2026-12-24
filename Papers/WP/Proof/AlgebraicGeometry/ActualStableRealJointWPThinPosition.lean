import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinFootprint

/-! Limits of actual moving points agree with the source orbit and the fixed lower chart. -/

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

open StableMarkedFamilyOver Brody
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "P" => domains hr
local notation "Q" => source hr
local notation "I₀" => Index (families hr)
local notation "I₁" => Index (families (stable_succ hr))
local notation "U₀" => Model (WP.dimension g n)
local notation "U₁" => Model (WP.dimension g (n + 1))
local notation "F" => forget hr
variable (j : Index (families hr))
local notation "G" => StableMarkedFamilyOver.family ((domains hr).family j)
local notation "s₀" => (P j).coordinates.point
local notation "π₀" => (G).prestable.projection
local notation "O₁" => (source hr).Orbits

variable (i : Index (families (stable_succ hr)))
local notation "J" => (forget hr).onIndex i
local notation "A" => comparisons hr ((forget hr).onIndex i) j
local notation "L₁" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (forget hr i)))
local notation "L₂" => MarkedChartSpan.left (Pair.span (A))
local notation "L₃" => MarkedChartSpan.right (Pair.span (A))
local notation "L" => pullback L₁ L₂
local notation "q₁" => pullback.fst L₁ L₂
local notation "q₂" => pullback.snd L₁ L₂
local notation "q" => Passage.place (forget hr) (comparisons hr) i j
variable {x : Model (WP.dimension g n)} {y : Model (WP.dimension g (n + 1))}

theorem at_place (hy : y ∈ (Q i).coordinates.domain) (hx : x ∈ (P j).coordinates.domain)
    {z : Point (G).prestable.curve} (h : Footprint j ((Q).orbit ⟨i, y, hy⟩) x z) :
    ∃ w : Point L, w ≫ q₁ = (F i).point y ∧ w ≫ q₂ ≫ L₃ = s₀ x ∧ w ≫ q = z := by
  obtain ⟨k,t,ht,a,he,hz⟩ := h
  obtain ⟨b⟩ := ((Q).orbit_eq ⟨k,t,ht⟩ ⟨i, y, hy⟩).mp he
  obtain ⟨d,hd⟩ := (F).fixed_transfer i hy ht b.symm a
  obtain ⟨w,h₁,h₂,h₃⟩ := Passage.represent (F) (comparisons hr) i j hy hx d
  exact ⟨w,h₁,h₂,h₃.trans (by rw [hd,hz])⟩

theorem footprint_lift (hy : y ∈ (Q i).coordinates.domain) (hx : x ∈ (P j).coordinates.domain)
    {I : Type} (l : Ultrafilter I) {u : I → U₁} {v : I → U₀}
    (hu : Tendsto u l (𝓝 y)) (hv : Tendsto v l (𝓝 x))
    (z : I → Point (G).prestable.curve)
    (h : ∀ᶠ t in (l : Filter I), ∃ ht : u t ∈ (Q i).coordinates.domain,
      Footprint j ((Q).orbit ⟨i, u t, ht⟩) (v t) (z t)) :
    ∃ a : Point (G).prestable.curve, Footprint j ((Q).orbit ⟨i, y, hy⟩) x a ∧
      Converges z l a := by
  classical
  have hh : ∀ᶠ t in (l : Filter I), ∃ w : Point L, w ≫ q₁ = (F i).point (u t) ∧
      w ≫ q₂ ≫ L₃ = s₀ (v t) ∧ w ≫ q = z t := by
    filter_upwards [h,hv.eventually ((P j).coordinates.isOpen.eventually_mem hx)] with t ht ht'
    exact at_place j i ht.choose ht' ht.choose_spec
  let _ : Nonempty (Point L) := ⟨hh.exists.choose_spec.choose⟩
  let w := fun t => Classical.epsilon fun b : Point L => b ≫ q₁ = (F i).point (u t) ∧
      b ≫ q₂ ≫ L₃ = s₀ (v t) ∧ b ≫ q = z t
  have hw : ∀ᶠ t in (l : Filter I), w t ≫ q₁ = (F i).point (u t) ∧
      w t ≫ q₂ ≫ L₃ = s₀ (v t) ∧ w t ≫ q = z t :=
    hh.mono fun _ h' => Classical.epsilon_spec h'
  obtain ⟨a,ha,ha₁,ha₂⟩ := Passage.limit (F) (comparisons hr) i j hy hx hu hv w
    (hw.mono fun _ h' => ⟨h'.1,h'.2.1⟩)
  obtain ⟨d,hd⟩ := Passage.evaluate (F) (comparisons hr) i j hy ha₁ ha₂
  let _ := (A).affine
  let _ := (P J).affine
  let _ := (F i).chart.affine
  exact ⟨a ≫ q,⟨i,y,hy,d,rfl,hd⟩,⟨_,inferInstance,q,w,a,ha,rfl,hw.mono fun _ h' => h'.2.2⟩⟩

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
