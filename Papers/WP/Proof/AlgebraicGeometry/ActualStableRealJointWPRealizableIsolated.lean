import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizable

/-! An actual fixed marked class has an isolated preimage in each smooth parameter chart. -/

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

open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
variable (h : 2 < 2 * g + n)
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0
  (actualGeometricMarkingGroup (Pₙ))
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "Iₙ" => Index (families h)
local notation "Raw" => BorderedWP.MarkedRepresentation (Pₙ) 0
local notation "Yₙ" i:max z:max => Pieces.curve (domains h) i (complexify (WP.dimension g n) z)

theorem isolated_arrow {i : Index (families h)} {x : V} (hx : x ∈ smoothOpen h i) :
    ∀ᶠ z in 𝓝[≠] x, ¬ Nonempty ((Yₙ i x) ⟶ (Yₙ i z)) := by
  let c := complexify d₀
  obtain ⟨u,hu,_,he⟩ := cutoff_at (domains h) i (c x)
    ((domains h i).coordinates.isOpen.mem_nhds hx.1) (Subset.refl _)
  let _ := finite_targets u (comparisons h) hx.1
  let S := Set.range (fun w : u.targets i (c x) => c.symm w.val.val)
  have hs : S.Finite := Set.finite_range _
  have ht : ∀ᶠ y in 𝓝 x, c y ∈ u.support := by
    filter_upwards [((u.smooth.continuous.comp c.continuous).continuousAt
      (x := x)).eventually_ne (show u.weight (c x) ≠ 0 by rw [he]; exact one_ne_zero)]
      with y hy
    exact u.supported _ hy
  have hm : (S \ {x})ᶜ ∈ 𝓝 x :=
    (hs.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht,mem_nhdsWithin_of_mem_nhds hm,
    self_mem_nhdsWithin] with z hz hn hxz ha
  have ho : Nonempty ((Yₙ i x) ⟶ (domains h).curve u.target (c z)) := by
    rw [hu]
    exact ha
  exact hn ⟨⟨⟨⟨c z,hz⟩,ho⟩,c.symm_apply_apply z⟩,hxz⟩

theorem isolated_class (hm : AlgebraicMaps h) {i : Index (families h)} {x : V}
    (hx : x ∈ smoothOpen h i) (u : V → Raw)
    (hu : ∀ᶠ z in 𝓝 x, ∃ _ : Smooth (Yₙ i z).prestable.projection,
      UniformizedBy h (Yₙ i z) (u z)) :
    ∀ᶠ z in 𝓝[≠] x, toMarkedClass (u z) ≠ toMarkedClass (u x) := by
  obtain ⟨hs,hh⟩ := hu.self_of_nhds
  filter_upwards [isolated_arrow h hx,mem_nhdsWithin_of_mem_nhds hu] with z hn hz he
  obtain ⟨hs',hh'⟩ := hz
  exact hn ((pointedEquiv h hm).symm.nonempty_congr.mp
    ((UniformizedBy.equivalent h _ _ hh hh').mp
      (congrArg (forgetMarking (Pₙ) 0) he.symm)))

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
