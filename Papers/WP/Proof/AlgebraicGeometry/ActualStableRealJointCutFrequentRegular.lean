import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutRechartUniform
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenRegular

/-! The locus where the physical volume is nonzero is dense on smooth charts. -/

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

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} (F : ClassicalFNCoordinates D 0)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P 0 M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P 0
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P 0
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P 0}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P 0}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


open WP.V5.Local.ConformalWitness.ScreenedFiniteCap


open Reflection Filling.Developing.Mirror
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal


open Surgery


theorem frequent_regular (J : Identification g C) (α : Idx → V → Alt d₀ 2)
    (h : CuffSites (hr := hr) F C J α)
    (ha : ∀ i, ∀ y ∈ smoothOpen hr i, 0 ≤ liouville (α i y))
    (i : Idx) (x : V) (hx : x ∈ smoothOpen hr i) :
    ∃ᶠ y in 𝓝 x, liouville (α i y) ≠ 0 := by
  obtain ⟨w, _, hw⟩ := h i x hx
  let f := coordinates F C w 1
  let b := BorderedWP.move P 0 C 1 ∘ w
  have hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y ∧ ∀ᶠ z in 𝓝[≠] y, f z ≠ f y := by
    filter_upwards [(smooth_open hr i).eventually_mem hx, eventually_eventually_nhds.mpr hw]
      with y hy hu
    obtain ⟨⟨r, hr₀⟩, hc⟩ := hu.self_of_nhds
    refine ⟨(hc 1).1, ?_⟩
    filter_upwards [Surface.isolated_arrow hr hy, mem_nhdsWithin_of_mem_nhds hu] with z hz ht he
    obtain ⟨s, hs⟩ := ht.1
    have he' : b z = b y := (coords_measurable F).injective he
    have h₁ (t) : b t = w t := C.action.one_smul _
    rw [h₁, h₁] at he'
    exact hz ((J.classify _ _ r s).mp (hr₀.trans
      ((congrArg (forgetMarking P 0) he'.symm).trans hs.symm)))
  refine ((Surface.full_rank f x hf).and_eventually
    ((smooth_open hr i).eventually_mem hx |>.and hw)).mono ?_
  rintro y ⟨hn, hy, hw'⟩
  obtain ⟨A, _, hc, hA⟩ := cuff_regular_of_rank F (m := b)
    (hw'.2 1).1 _ (hw'.2 1).2 (ha i y hy) hn
  exact right_ne_zero_of_mul ((signed_jacobian hc hA).trans_ne one_ne_zero)

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
