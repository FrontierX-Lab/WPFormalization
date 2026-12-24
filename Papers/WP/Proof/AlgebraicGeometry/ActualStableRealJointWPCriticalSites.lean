import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCriticalDerivative

/-! A single neighbourhood controls all changes of marking. -/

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
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}


open SmoothCurves

variable (J : Identification g C)
  (α : Index (families hr) → RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)
local notation "Γ₀" => MappingClass P M

def cuffSite (i : Idx) (w : V → X₀) : Set V :=
  {y | (∃ r, J.proj ((domains hr).curve i (complexify _ y)) r = forgetMarking P L (w y)) ∧
    ∀ b : Γ₀, ContDiffAt ℝ 1 (coordinates F C w b) y ∧
      ∀ v t, α i y ![v,t] = cuffPairing F (BorderedWP.move P L C b ∘ w) y v t}

def CuffSites : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ w : V → X₀, ContinuousAt w y ∧ cuffSite (hr := hr) F C J α i w ∈ 𝓝 y

theorem sites_pullback (h : CuffSites (hr := hr) F C J α) : CuffPullback (hr := hr) F J α := by
  intro i y hy
  obtain ⟨w,hw,hu⟩ := h i y hy
  refine ⟨w,hw,?_,fun b => ?_⟩
  · filter_upwards [hu] with z hz using hz.1
  filter_upwards [hu] with z hz using (hz.2 b).2

theorem regular_packet (h : CuffSites (hr := hr) F C J α)
    (hp : ∀ i, ∀ y ∈ smoothOpen hr i, 0 ≤ liouville (α i y)) : J.RegularLoci hr F α := by
  intro i y hy hn
  obtain ⟨w,hw,hu⟩ := h i y hy
  refine ⟨w,hw,?_,fun b => ?_⟩
  · filter_upwards [hu] with z hz using hz.1
  obtain ⟨hs,he⟩ := (mem_of_mem_nhds hu).2 b
  have hd : ContinuousAt (fun z => (fderiv ℝ (coordinates F C w b) z).det) y :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (hs.continuousAt_fderiv one_ne_zero)
  have hrank : (fderiv ℝ (coordinates F C w b) y).det ≠ 0 :=
    cuff_rank F (m := BorderedWP.move P L C b ∘ w) hs _ he hn
  filter_upwards [hu,hd.eventually_ne hrank,(smooth_open hr i).eventually_mem hy]
    with z hz hz' hs'
  exact cuff_regular_of_rank F (m := BorderedWP.move P L C b ∘ w) (hz.2 b).1 _
    (hz.2 b).2 (hp i z hs') hz'

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
