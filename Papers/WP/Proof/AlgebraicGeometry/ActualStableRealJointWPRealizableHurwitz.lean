import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyGermOmit

/-! An ordinary sequence of plots has constant germ at a node of the limit fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
open ComplexEtale.Brody ComplexEtale.Sheet

theorem collapse {g n : ℕ} {I : Type} {T : Scheme.{0}} [IsAffine T] [IsLocallyNoetherian T]
    (C : StableMarkedCurveFamily T g n) (v : Point T)
    (l : Ultrafilter I) (a : ℂ → Point C.prestable.curve)
    (D : I → ℂ → Point C.prestable.curve) (z : ℂ)
    (hs : a z (IsLocalRing.closedPoint ℂ) ∉ C.prestable.projection.smoothLocus)
    (he : ∀ᶠ w in 𝓝 z, Plot a w ∧ a w ≫ C.prestable.projection = v ∧
      Brody.Converges (fun t : I × ℂ => D t.1 t.2) ((l : Filter I) ×ˢ 𝓝 w) (a w) ∧
      ∀ᶠ t in ((l : Filter I) ×ˢ 𝓝 w), Plot (D t.1) t.2 ∧ Brody.Ordinary C (D t.1 t.2)) :
    ∀ᶠ w in 𝓝 z, a w = a z := by
  obtain ⟨W,hW,r,hr,x,hx⟩ := through (a z)
  have hn' : r (x (IsLocalRing.closedPoint ℂ)) ∉ C.prestable.projection.smoothLocus := by
    change (x ≫ r) (IsLocalRing.closedPoint ℂ) ∉ _
    rw [hx]
    exact hs
  obtain ⟨X,Y,hX,hY,hc⟩ := node_coordinates C r x hn'
  obtain ⟨b,hb,hb'⟩ := he.self_of_nhds.1.lift r hx
  have hx' : x = b z := (cancel_mono r).mp (hx.trans hb'.self_of_nhds.symm)
  subst x
  have h := he.mono fun _ hm => And.intro hm.1 hm.2.2
  have hX' : ∀ᶠ w in 𝓝 z, X (b w) = 0 := by
    apply germ_omit (P := Brody.Ordinary C) h r b hb' X hX
    filter_upwards [hc] with y hy
    refine ⟨hy.1,fun d w hw hd => (hy.2.2.1 d w hw hd).1,fun hm => ?_⟩
    exact (hy.2.2.2.1 (by rw [← Category.assoc]; exact hm.1)).1
  have hY' : ∀ᶠ w in 𝓝 z, Y (b w) = 0 := by
    apply germ_omit (P := Brody.Ordinary C) h r b hb' Y hY
    filter_upwards [hc] with y hy
    refine ⟨hy.2.1,fun d w hw hd => (hy.2.2.1 d w hw hd).2,fun hm => ?_⟩
    exact (hy.2.2.2.1 (by rw [← Category.assoc]; exact hm.1)).2
  have hlim : Tendsto b (𝓝 z) (around (b z)) := tendsto_around.mpr fun t =>
    (hb.self_of_nhds t).continuousAt
  filter_upwards [hlim.eventually hc,hX',hY',hb',he] with w hw hx₁ hy₁ hw' hm
  have hbw := hw.2.2.2.2 (by
    rw [← Category.assoc,← Category.assoc,hw',hx,hm.2.1,he.self_of_nhds.2.1]) hx₁ hy₁
  rw [← hw',hbw,hx]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
