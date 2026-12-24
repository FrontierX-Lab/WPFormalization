import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource
import Papers.WP.Proof.Spectral.Cusps.CriticalCuspTargets
import Papers.WP.Proof.Spectral.Cusps.ActualCuspPullback
import Papers.WP.Proof.Spectral.Cheeger.CheegerTargets

/-! Admission-free adapters from the ordinary classical WP source to ONE fixed
actual operator/cusp family. All observables are definitions. The regularity
records certify only specified actual objects, never new statistics. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Wrappers
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B : WP.V5.Local.Joint.SourceBundle A hc}
  (W : ClassicalWPSource B)

def sourceLift (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) :=
  ((W.typeData g n hs).sourceCusps X).lift

instance sourceLift_discrete (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (sourceLift W g n hs X).group :=
  ((W.typeData g n hs).sourceCusps X).discrete

instance sourceLift_free (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (sourceLift W g n hs X).group ℍ :=
  ((W.typeData g n hs).sourceCusps X).free

instance sourceLift_finiteArea (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    IsFiniteMeasure (ActualPDE.surfaceArea (sourceLift W g n hs X).group) := by
  constructor
  have h := (liftForward_measurePreserving (B.group g n hs X)
    (sourceLift W g n hs X) (B.geometry g n hs X)).measure_preimage
      (s := univ) MeasurableSet.univ.nullMeasurableSet
  rw [show ActualPDE.surfaceArea (sourceLift W g n hs X).group univ =
    area (B.group g n hs X) univ by simpa only [preimage_univ] using h]
  exact lt_top_iff_ne_top.mpr (B.cofinite g n hs X).2

/-- Only single-valuedness of the already fixed closed differential relation. -/
def SourceGraphCertificates : Prop := ∀ g n hs (X : G.Moduli g n (fun _ => 0)),
  PartialSpectral.GraphSingleValued
    (ActualOperator.closedDifferentialGraph (sourceLift W g n hs X).group)

variable (hG : SourceGraphCertificates W)

def literalFamily (g n : ℕ) (hs : WP.Stable g n) : LiftedFamily (B.group g n hs) where
  lift := sourceLift W g n hs
  discrete := sourceLift_discrete W g n hs
  free := sourceLift_free W g n hs
  geometry := B.geometry g n hs
  cofinite := B.cofinite g n hs
  graph := hG g n hs

def literalCuspData : AllCuspData B (literalFamily W hG) where
  atlas g n hs X := ((W.typeData g n hs).sourceCusps X).atlas
  count_eq g n hs X := by
    have h := Fintype.card_congr (((W.typeData g n hs).sourceCusps X).labels)
    simpa only [Fintype.card_fin] using h.symm

/-- On the original WP source the Fubini and multiplicity-additivity
fields require only the actual closed cusp classes and reducing
low eigenspaces. The source area finiteness is supplied here. -/
theorem literal_source_spectralSplit_of_closure_and_eigenspaces
    (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (hclosure : Cusps.CuspClosureIdentificationTarget ((literalCuspData W hG).atlas g n hs X))
    (hsplit : ∀ lam ∈ Ico (0 : ℝ) (1 / 4),
      PartialSpectral.eigenspace (ActualOperator.laplacian (sourceLift W g n hs X).group
        (hG g n hs X)) lam =
      Cusps.cuspidalEigenspace ((literalCuspData W hG).atlas g n hs X) (hG g n hs X) lam ⊔
      Cusps.residualEigenspace ((literalCuspData W hG).atlas g n hs X) (hG g n hs X) lam) :
    Cusps.SpectralSplitIdentificationTarget ((literalCuspData W hG).atlas g n hs X) (hG g n hs X) := by
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea (sourceLift W g n hs X).group) :=
    sourceLift_finiteArea W g n hs X
  exact Cusps.actual_spectralSplit_of_closure_and_eigenspaces _ _ hclosure hsplit

/-- The remaining split input on the original WP source is precisely the
reducing eigenspace decomposition below one quarter. -/
theorem literal_source_spectralSplit_of_eigenspaces
    (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (hsplit : ∀ lam ∈ Ico (0 : ℝ) (1 / 4),
      PartialSpectral.eigenspace (ActualOperator.laplacian (sourceLift W g n hs X).group
        (hG g n hs X)) lam =
      Cusps.cuspidalEigenspace ((literalCuspData W hG).atlas g n hs X) (hG g n hs X) lam ⊔
      Cusps.residualEigenspace ((literalCuspData W hG).atlas g n hs X) (hG g n hs X) lam) :
    Cusps.SpectralSplitIdentificationTarget ((literalCuspData W hG).atlas g n hs X) (hG g n hs X) := by
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea (sourceLift W g n hs X).group) :=
    sourceLift_finiteArea W g n hs X
  exact Cusps.actual_spectralSplit_of_eigenspaces _ _ hsplit

/-- Independent classical regularity of fixed actual spectral observables.
Finite spectrum/Radon/counting, Borel regularity and orthogonal decomposition
are allowed; NO mean bound, trace asymptotic, count matching, limit or exclusion
is a field. The source probability is fixed by W, never supplied separately. -/
structure SpectralClassicalRegularity : Prop where
  lowCounting : ∀ g n hs, LowCountingCertificate (literalFamily W hG g n hs)
  lowMeasurable : ∀ g n hs, Measurable
    (actualLowPoint (literalFamily W hG g n hs) (lowCounting g n hs))
  gapMeasurable : ∀ g n hs, Measurable (actualGapVariable (literalFamily W hG g n hs))
  residualCounting : ∀ g n hs X, CountingCertificate _
    (Cusps.residualLowMeasure ((literalCuspData W hG).atlas g n hs X) (hG g n hs X))
  cuspidalCounting : ∀ g n hs X, CountingCertificate _
    (Cusps.cuspidalLowMeasure ((literalCuspData W hG).atlas g n hs X) (hG g n hs X))
  residualMeasurable : ∀ g n hs, Measurable (fun X => packageMeasure _
    (Cusps.residualLowMeasure ((literalCuspData W hG).atlas g n hs X) (hG g n hs X))
    (residualCounting g n hs X))
  cuspidalMeasurable : ∀ g n hs, Measurable (fun X => packageMeasure _
    (Cusps.cuspidalLowMeasure ((literalCuspData W hG).atlas g n hs X) (hG g n hs X))
    (cuspidalCounting g n hs X))
  splitIdentification : ∀ g n hs X, Cusps.SpectralSplitIdentificationTarget
    ((literalCuspData W hG).atlas g n hs X) (hG g n hs X)
  uniformRegularity : UniformCuspCountRegularity B (literalFamily W hG) (literalCuspData W hG)
  scaledCounting : ∀ g n hs,
    ScaledCountingCertificate (literalFamily W hG g n hs) P g n
  scaledMeasurable : ∀ g n hs, Measurable
    (actualScaledPoint (literalFamily W hG g n hs) P g n (scaledCounting g n hs))

def literalSequence (g n : ℕ → ℕ) (hs : ∀ i, WP.Stable (g i) (n i)) : SourceSequence B :=
  ⟨g, n, hs, fun i => literalFamily W hG (g i) (n i) (hs i)⟩

def sequenceCuspData (g n : ℕ → ℕ) (hs : ∀ i, WP.Stable (g i) (n i)) :
    CuspSequenceData B (literalSequence W hG g n hs) where
  atlas i X := (literalCuspData W hG).atlas (g i) (n i) (hs i) X
  count_eq i X := (literalCuspData W hG).count_eq (g i) (n i) (hs i) X

variable (R : SpectralClassicalRegularity W hG)

include R in
theorem sequenceTotalCertificates (g n : ℕ → ℕ) (hs : ∀ i, WP.Stable (g i) (n i)) :
    ProcessCertificates B (literalSequence W hG g n hs) where
  counting i := R.lowCounting (g i) (n i) (hs i)
  measurable i := R.lowMeasurable (g i) (n i) (hs i)
  gap_measurable i := R.gapMeasurable (g i) (n i) (hs i)
  positiveMass i := R.uniformRegularity.1 (g i) (n i) (hs i)

include R in
theorem sequenceSplitCertificates (g n : ℕ → ℕ) (hs : ∀ i, WP.Stable (g i) (n i)) :
    SplitCountingCertificates B (literalSequence W hG g n hs) (sequenceCuspData W hG g n hs) where
  residual i X := R.residualCounting (g i) (n i) (hs i) X
  cuspidal i X := R.cuspidalCounting (g i) (n i) (hs i) X
  positiveMass i := R.uniformRegularity.1 (g i) (n i) (hs i)
  residualMeasurable i := R.residualMeasurable (g i) (n i) (hs i)
  cuspidalMeasurable i := R.cuspidalMeasurable (g i) (n i) (hs i)

include R in
theorem sequenceScaledCertificates (g n : ℕ → ℕ) (hs : ∀ i, WP.Stable (g i) (n i)) :
    ScaledProcessCertificates B (literalSequence W hG g n hs) where
  counting i := R.scaledCounting (g i) (n i) (hs i)
  measurable i := R.scaledMeasurable (g i) (n i) (hs i)
  gap_measurable i := R.gapMeasurable (g i) (n i) (hs i)
  positiveMass i := R.uniformRegularity.1 (g i) (n i) (hs i)

/-- This is literally the corrected canonical eventual geometry condition.
The private older Target bodies are not used; closed finite prefixes are allowed. -/
def EventualActualNoncompact (g n : ℕ → ℕ) (hs : ∀ i, WP.Stable (g i) (n i)) : Prop :=
  ∀ᶠ i : ℕ in atTop, ∀ X : G.Moduli (g i) (n i) (fun _ => 0),
    ¬ IsCompact (univ : Set (ActualPDE.Surface (sourceLift W (g i) (n i) (hs i) X).group))

/-- Fixed-geometry Cheeger facts, independent of every statistical assertion. -/
structure CheegerClassicalRegularity : Prop where
  finite : ∀ g n hs X, Cheeger.actualBVCheeger (sourceLift W g n hs X).group < ⊤
  positive : ∀ g n hs X, 0 < Cheeger.actualBVCheeger (sourceLift W g n hs X).group
  measurable : ∀ g n hs, Measurable (fun X =>
    WP.Analysis.RelaxedCheeger.finiteCheeger
      (ActualPDE.surfaceArea (sourceLift W g n hs X).group) (finite g n hs X))
  smoothIdentification : ∀ g n hs X,
    Cheeger.SmoothBVIdentificationTarget (sourceLift W g n hs X).group

theorem sequenceCheegerFinite (C : CheegerClassicalRegularity W)
    (g n : ℕ → ℕ) (hs : ∀ i, WP.Stable (g i) (n i)) :
    SourceCheegerFinite B (literalSequence W hG g n hs) :=
  fun i X => C.finite (g i) (n i) (hs i) X

end WP.V5.Task2.CriticalMoving.Wrappers
