import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRateLift

/-! Analytic lifts of the two marked sections into the same relative disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z W : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

open Metric
variable {R : Type} [CommRing R]
open WP.Geometry WP.AlgebraicGeometry.CurveGenus



variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem analytic_value_at {s : E → Point (Spec (CommRingCat.of R))} {x : E}
    (hs : AnalyticPoints s x) (r : R) : AnalyticAt ℂ (fun z => pull (s z) r) x := by
  have h : (fun z => pull (s z) r) = fun z =>
      complexPointEval (s z) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) :=
    funext fun z => Smoothing.element (s z) r
  rw [h]
  exact (show RegularNear _ x from hs).self_of_nhds _

theorem paired_analytic [IsAffine S] (j : Z ⟶ W) [IsOpenImmersion j] (a : S ⟶ W)
    {s : E → Point S} {x : E} (hs : AnalyticPoints s x)
    (m : Point Z) (hm : m ≫ j = s x ≫ a)
    {b : Point S → Point Z} (hb : ∀ᶠ y in around (s x), b y ≫ j = y ≫ a) :
    AnalyticPoints (b ∘ s) x := by
  obtain ⟨c,hc,he⟩ := analytic_pair_lift j a hs m hm
  have ts : Tendsto s (𝓝 x) (around (s x)) := tendsto_around.mpr
    fun r => ((show RegularNear _ x from hs).self_of_nhds r).continuousAt.tendsto
  have ht : b ∘ s =ᶠ[𝓝 x] c := by
    filter_upwards [ts.eventually hb,he] with z hz hz'
    exact (cancel_mono j).mp (hz.trans hz'.symm)
  filter_upwards [show RegularNear _ x from hc,eventually_eventually_nhds.mpr ht] with z hz he' r
  exact (hz r).congr (he'.mono fun _ h => congrArg (fun v => complexPointEval v r) h.symm)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
