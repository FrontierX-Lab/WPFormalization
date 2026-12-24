import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableSeparate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyUnmarked

/-! An ordinary sequence of plots has constant germ at a retained mark of the limit fibre. -/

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

open WP.Geometry WP.AlgebraicGeometry.CurveGenus
theorem collapse_mark {g n : ℕ} {I : Type} {T : Scheme.{0}} [IsAffine T] [IsLocallyNoetherian T]
    (C : StableMarkedCurveFamily T g n) (v : Point T)
    (l : Ultrafilter I) (a : ℂ → Point C.prestable.curve)
    (D : I → ℂ → Point C.prestable.curve) (z : ℂ)
    (i : Fin n) (hs : a z = v ≫ C.prestable.marks i)
    (he : ∀ᶠ w in 𝓝 z, Plot a w ∧ a w ≫ C.prestable.projection = v ∧
      Brody.Converges (fun t : I × ℂ => D t.1 t.2) ((l : Filter I) ×ˢ 𝓝 w) (a w) ∧
      ∀ᶠ t in ((l : Filter I) ×ˢ 𝓝 w), Plot (D t.1) t.2 ∧ Brody.Ordinary C (D t.1 t.2)) :
    ∀ᶠ w in 𝓝 z, a w = a z := by
  let _ : C.prestable.curve.IsSeparated :=
    ⟨by rw [← terminal.comp_from C.prestable.projection]; infer_instance⟩
  obtain ⟨U,s,hu,hs',_⟩ := actualStableMarkedIdeal_effectiveCartier_over_any_base C i
    (a z (IsLocalRing.closedPoint ℂ))
  let r := U.val.ι
  have hu' : Set.range (a z) ⊆ Set.range r := by
    rintro _ ⟨y,rfl⟩
    have : y = (IsLocalRing.closedPoint ℂ) := Subsingleton.elim _ _
    subst y
    exact ⟨⟨_,hu⟩,rfl⟩
  let t := IsOpenImmersion.lift r (a z) hu'
  have ht : t ≫ r = a z := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨b,hb,hb'⟩ := (he.self_of_nhds.1).lift r ht
  let f (w : Point U.val.toScheme) := complexPointEval w (U.val.topIso.inv s)
  have hf (w : Point U.val.toScheme) :
      f w = 0 ↔ w ≫ r = ((w ≫ r) ≫ C.prestable.projection) ≫ C.prestable.marks i := by
    rw [Category.assoc w]
    exact mark_eval C i U s hs' w
  have h₀ : f (b z) = 0 := (hf _).mpr (by rw [hb'.self_of_nhds,he.self_of_nhds.2.1,hs])
  have hh : ∀ᶠ w in 𝓝 z, f (b w) = 0 := by
    have hg := he.mono fun _ hm => And.intro hm.1 hm.2.2
    apply germ_omit (P := Brody.Ordinary C) hg r b hb' f h₀
    exact Eventually.of_forall fun y => ⟨point_self y _,fun d w _ hd => hd.self_of_nhds _,
      fun hy h₁ => hy.2 i ((hf _).mp h₁)⟩
  filter_upwards [hb',hh,he] with w hw hw' hv
  have h' := (hf _).mp hw'
  rw [hw,hv.2.1,← hs] at h'
  exact h'

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
