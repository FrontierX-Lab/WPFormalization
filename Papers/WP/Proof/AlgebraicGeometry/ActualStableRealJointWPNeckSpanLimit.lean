import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckForgetLift
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionReverse

/-! A limiting label descends through an actual cartesian comparison span. -/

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
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Brody
variable {g n : ℕ} {W T S : Scheme.{0}} {q : S ⟶ k₀} {p : T ⟶ k₀}
    {G : StableMarkedCurveFamily S g n} {F : StableMarkedCurveFamily T g n}
    (L : MarkedChartSpan q p G F W) [IsAffine W] [IsAffine S] [IsAffine T]
    {I : Type} (l : Ultrafilter I)
local notation "𝓛" => (l : Filter I)
attribute [local instance] PointedPrestableFamily.proper

theorem span_mark_limit {a : I → Point G.prestable.curve} {b : I → Point F.prestable.curve}
    {u : I → Point W} {x : Point G.prestable.curve} {w : Point W} (t : Fin n)
    (ha : Converges a 𝓛 x) (hb : Converges b 𝓛 ((w ≫ L.right) ≫ F.prestable.marks t))
    (hu : PointLimit u 𝓛 w)
    (hv : ∀ᶠ i in 𝓛, ∃ z : Point L.curve, z ≫ L.projection = u i ∧
      z ≫ L.toLeft = a i ∧ z ≫ L.toRight = b i) :
    x = (w ≫ L.left) ≫ G.prestable.marks t := by
  classical
  obtain ⟨A,hA,j,c,y,hc,hy,hj⟩ := hb
  let k := j ≫ F.prestable.projection
  let R := pullback k L.right
  let r := pullback.fst k L.right
  let s := pullback.snd k L.right
  let D := L.rightCart.lift (r ≫ j) s
    (show (r ≫ j) ≫ F.prestable.projection = s ≫ L.right by
      rw [Category.assoc]; exact pullback.condition)
  have hD : D ≫ L.toRight = r ≫ j := L.rightCart.lift_fst _ _ _
  have hP : D ≫ L.projection = s := L.rightCart.lift_snd _ _ _
  have he : ∀ᶠ i in 𝓛, ∃ v : Point R, v ≫ r = c i ∧ v ≫ s = u i ∧
      v ≫ D ≫ L.toLeft = a i := by
    filter_upwards [hv,hj] with i hi hi'
    obtain ⟨z,hz,h₁,h₂⟩ := hi
    have h : c i ≫ k = u i ≫ L.right := by
      rw [show k = _ from rfl,← Category.assoc,hi',← h₂,Category.assoc,L.rightCart.w,
        ← Category.assoc,hz]
    let v := pullback.lift _ _ h
    have hr : v ≫ r = c i := pullback.lift_fst _ _ _
    have hs : v ≫ s = u i := pullback.lift_snd _ _ _
    have hd : v ≫ D = z := by
      apply L.rightCart.hom_ext
      · rw [Category.assoc,hD,← Category.assoc,hr,hi',h₂]
      · rw [Category.assoc,hP,hs,hz]
    exact ⟨v,hr,hs,by rw [← Category.assoc,hd,h₁]⟩
  let _ : Nonempty (Point R) := ⟨he.exists.choose_spec.choose⟩
  let v := fun i => Classical.epsilon fun z : Point R =>
    z ≫ r = c i ∧ z ≫ s = u i ∧ z ≫ D ≫ L.toLeft = a i
  have hv' : ∀ᶠ i in 𝓛, v i ≫ r = c i ∧ v i ≫ s = u i ∧ v i ≫ D ≫ L.toLeft = a i :=
    he.mono fun _ h => Classical.epsilon_spec h
  have hm := finite_pair_limit (w := v) (l := l) (x := y) (y := w) (𝟙 (pullback k L.right))
  rw [Category.id_comp,Category.id_comp] at hm
  obtain ⟨o,ho,hr,hs⟩ := hm (hc.congr (hv'.mono fun _ h => h.1.symm))
    (hu.congr (hv'.mono fun _ h => h.2.1.symm))
  have hd : o ≫ D = w ≫ L.marks t := by
    apply L.rightCart.hom_ext
    · rw [Category.assoc,hD,← Category.assoc,hr,hy,Category.assoc,Category.assoc,
        L.rightMarks]
    · rw [Category.assoc,hP,hs,Category.assoc,L.section_eq,Category.comp_id]
  have hl : o ≫ D ≫ L.toLeft = (w ≫ L.left) ≫ G.prestable.marks t := by
    rw [← Category.assoc,hd,Category.assoc,L.leftMarks,Category.assoc]
  apply Converges.unique G.prestable.projection ha
  exact ⟨R,inferInstance,D ≫ L.toLeft,v,o,ho,hl,hv'.mono fun _ h => h.2.2⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
