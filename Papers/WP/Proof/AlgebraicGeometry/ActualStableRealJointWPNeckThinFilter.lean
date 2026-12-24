import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSmallStep

/-! A common ultrafilter records the vanishing displacement scale and chart specialization. -/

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


open Metric Brody WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
local notation "SL₂" => SL(2, ℝ)
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
variable {I : Type} (l : Ultrafilter I)
local notation "L" => (l : Filter I)

def thinFilter : Ultrafilter (ℝ × I) :=
  (Ultrafilter.of (𝓝[>] (0 : ℝ))).bind fun r => l.map (Prod.mk r)

theorem thin_event {p : ℝ × I → Prop} (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ j in L, p (r, j)) :
    ∀ᶠ s in (thinFilter l : Filter (ℝ × I)), p s :=
  h.filter_mono (Ultrafilter.of_le _)

theorem thin_projection :
    Tendsto Prod.snd (thinFilter l : Filter (ℝ × I)) L := by
  intro A hA
  exact thin_event l (p := fun y => y.2 ∈ A) (Eventually.of_forall fun _ => hA)

theorem thin_radius :
    Tendsto (fun z : ℝ × I => 2 * z.1) (thinFilter l : Filter (ℝ × I)) (𝓝 (0 : ℝ)) := by
  have ht : Tendsto Prod.fst (thinFilter l : Filter (ℝ × I)) (𝓝[>] (0 : ℝ)) := by
    intro A hA
    exact thin_event l (p := fun y => y.1 ∈ A)
      ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ A from hA).mono fun _ hr => Eventually.of_forall fun _ => hr)
  simpa only [mul_zero] using (ht.mono_right nhdsWithin_le_nhds).const_mul 2

theorem thin_converges {X : Scheme.{0}} {a : ℝ × I → Point X} {p : Point X}
    (h : ∀ r : ℝ, 0 < r → Converges (fun j => a (r, j)) L p) :
    Converges a (thinFilter l : Filter (ℝ × I)) p := by
  obtain ⟨T,hT,t,ht,u,hu⟩ := Brody.through p
  let _ : Nonempty (Point T) := ⟨u⟩
  choose! b hb hb' using fun r hr => (h r hr).lift t hu
  refine ⟨T,hT,t,fun z => b z.1 z.2,u,?_,hu,?_⟩
  · intro f A hA
    apply thin_event
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hb r hr f hA
  apply thin_event
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hb' r hr


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
