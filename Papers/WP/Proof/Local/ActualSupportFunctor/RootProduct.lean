import Papers.WP.Proof.Local.ActualSupportFunctor.Functor
import Papers.WP.Proof.Local.ActualCutFibres.RootProduct

/-! Actual same-G component support-fibre products. All conjugacy and group
Borel inputs are now actual proofs. Only the genuine normal TOTAL quotient
regularity remains open; this file asserts no paper bound or shape MI whole.
Allowed loop flips, original ordered edges and slot factors are untouched. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal BigOperators
universe u v w z
namespace WP.V5.ActualSupportFunctor
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.ActualCutFibres WP.V5.DecoratedCutCandidate WP.Critical
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedGenus WP.V5.Stage1.CarrierCut
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W0 : ClassicalWPSource B) (S : ClassicalBorderedSlices W0)
  {T : MulticurveTopology.{u,v,w,z} G H} {g n r q : ℕ}

/-- The SAME G component fibre; its representative belongs to the actual
holonomy slice fixed by the source, rather than a newly chosen native model. -/
def actualComponentFibre (o : T.Orbit g n r) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (c : Fin (T.cut o).components) : CutModuli (W0:=W0) (o:=o) S → ℝ≥0∞ :=
  componentScalar W0 S o (actualFibre R j f) (actualFibre_conjugacy R j f hf) c

theorem actualComponentFibre_of_representedBy (o : T.Orbit g n r) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (c : Fin (T.cut o).components) (t : CutModuli (W0:=W0) (o:=o) S)
    (rho : PieceRepresentation W0 o t.1.val c) (hrho : representedBy W0 S o t c rho) :
    actualComponentFibre W0 S o R j f hf c t = actualFibre R j f
      (representedCoreGroup (pieceReference W0 o c) ((T.cut o).boundaryLengths t.1.val c) rho) :=
  componentScalar_of_representedBy W0 S o (actualFibre R j f)
    (actualFibre_conjugacy R j f hf) c t rho hrho

def actualRootProduct (K : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ)
    (o : RootedOrbits T K U h (g:=g) (n:=n)) (R : ℝ) (j : Fin q → ℕ)
    (f : ∀ i, (Fin (j i) → PSL2) → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    CutModuli (W0:=W0) (o:=o.val) S → ℝ≥0∞ :=
  rootProduct W0 S K U h o (fun i => actualFibre R (j i) (f i))
    (fun i => actualFibre_conjugacy R (j i) (f i) (hf i))

/-- A true unconditional finite-action property of the actual fibre product.
It does not require either of the unresolved moduli Borel hypotheses. -/
theorem actualRootProduct_invariant (K : CutSkeleton r q) (hK : K.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ)
    (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)
    (o : RootedOrbits T K U h (g:=g) (n:=n)) (R : ℝ) (j : Fin q → ℕ)
    (f : ∀ i, (Fin (j i) → PSL2) → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    InvariantObservable W0 S o.val (actualRootProduct W0 S K U h o R j f hf) :=
  rootProduct_invariant W0 S K U h o (fun i => actualFibre R (j i) (f i))
    (fun i => actualFibre_conjugacy R (j i) (f i) (hf i)) hK hU hlarge

/-- Precise conditional Borel composition with the two ordinary geometric
regularity goals, not with an assumed observable-bound or paper conclusion. -/
theorem measurable_actualRootProduct_of_standard_sources
    (K : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ)
    (o : RootedOrbits T K U h (g:=g) (n:=n)) (R : ℝ) (j : Fin q → ℕ)
    (f : ∀ i, (Fin (j i) → PSL2) → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (hRaw : ∀ i∈U, RawTotalStandardBorelTarget
      (pieceReference W0 o.val (rootVertex K U h o i)) (zeroSlots o.val (rootVertex K U h o i)))
    (hSep : ∀ i∈U, UnmarkedTotalSeparatedTarget
      (pieceReference W0 o.val (rootVertex K U h o i)) (zeroSlots o.val (rootVertex K U h o i))) :
    Measurable (actualRootProduct W0 S K U h o R j f hf) := by
  apply rootProduct_measurable_of_total
  intro i hi
  exact measurable_totalActualFibre_of_standard_sources _ R (j i) (f i) (hf i) _
    (hRaw i hi) (hSep i hi)
end WP.V5.ActualSupportFunctor
