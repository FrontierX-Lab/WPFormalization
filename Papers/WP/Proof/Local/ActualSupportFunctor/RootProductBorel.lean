import Papers.WP.Proof.Local.ActualSupportFunctor.RegularityBorel
import Papers.WP.Proof.Local.ActualSupportFunctor.RootProduct

/-! Actual SAME-G component and root-product Borel consequences. Same
functions and original measurable spaces; no explicit raw-SB/separation
premises, desired bounds, slot cancellations or whole-paper promotion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal
universe u v w z
namespace WP.V5.ActualSupportRegularity
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.ActualCutFibres WP.V5.ActualSupportFunctor WP.V5.DecoratedCutCandidate WP.Critical
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedGenus WP.V5.Stage1.CarrierCut
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W0 : ClassicalWPSource B) (S : ClassicalBorderedSlices W0)
  {T : MulticurveTopology.{u,v,w,z} G H} {g n r q : ℕ}

theorem measurable_actualComponentFibre (o : T.Orbit g n r) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (c : Fin (T.cut o).components) :
    Measurable (actualComponentFibre W0 S o R j f hf c) :=
  componentScalar_measurable_of_total W0 S o (actualFibre R j f)
    (actualFibre_conjugacy R j f hf) c
    (measurable_totalActualFibre (pieceReference W0 o c) R j f hf (zeroSlots o c))

/-- The original actual root product is Borel for every source, rooted
orbit, order family and Borel test family. No root rigidity bound is needed
for measurability; the independent invariance theorem keeps its own scope. -/
theorem measurable_actualRootProduct
    (K : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ)
    (o : RootedOrbits T K U h (g:=g) (n:=n)) (R : ℝ) (j : Fin q → ℕ)
    (f : ∀ i, (Fin (j i) → PSL2) → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    Measurable (actualRootProduct W0 S K U h o R j f hf) := by
  apply rootProduct_measurable_of_total
  intro i _hi
  exact measurable_totalActualFibre _ R (j i) (f i) (hf i) _

end WP.V5.ActualSupportRegularity
