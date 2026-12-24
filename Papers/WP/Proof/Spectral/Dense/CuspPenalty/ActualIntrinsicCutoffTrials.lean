import Papers.WP.Proof.Geometry.CuspOpeningActualCutTransport
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualOpenedCapTrials

/-! The original P.2 variational bound uses the very same intrinsic
cutoff property as the P.3 rejection screen. Each cap may be constructed
from its own original one-waist cut. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology BigOperators

namespace WP.V5.DenseGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral
open WP.V5.CuspOpening

/-- Every accepted intrinsic cutoff produces an actual ambient trial.
The centered spectral count needs only pairwise disjoint open cap images
and the P.2 budgets on those same physical areas. -/
theorem actual_good_individual_cut_caps_count_from_intrinsic_screen
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Δ)]
    (hG : GraphSingleValued (closedDifferentialGraph Δ))
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Δ)))
    {k : ℕ} (F : Fin k → Finset (Classes.Primitive Δ))
    (hs : ∀ i, ∀ c ∈ F i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ i, ∀ c ∈ F i, ∀ d ∈ F i, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen Δ (F i))
    (hDis : Pairwise fun i j => Disjoint (ambientComponentImage Δ (F i) (z i))
      (ambientComponentImage Δ (F j) (z j)))
    (A E : Fin k → ℝ) (η t : ℝ) (hA₀ : ∀ i, 0 ≤ A i) (hE₀ : ∀ i, 0 ≤ E i)
    (hC : ∀ i, HasOpeningCutoff (pieceGroup Δ (F i) (z i))
      (OrbitSurface.projection (pieceGroup Δ (F i) (z i)) '' pieceDomain Δ (F i) (z i))
      (ENNReal.ofReal (A i)) (ENNReal.ofReal (E i)))
    (hη : 0 < η) (ht : 0 < t) (ht4 : t < 1/4)
    (hB : ∀ i, 0 < (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F i) (z i)))
    (hSmall : ∀ i, η * (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F i) (z i)) ≤
      (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F i) (z i)) - A i -
      ((∑ j, (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F j) (z j))) /
        (ActualPDE.surfaceArea Δ).real univ) *
      (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F i) (z i)))
    (hTrial : ∀ i, E i ≤ t * (η * (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F i) (z i)))) :
    (k : ℝ≥0∞) ≤ pointSpectralMeasure (laplacian Δ hG) (Ioc 0 t) := by
  choose φ hCont hLip hRange hPlateau hArea hEnergy using fun i =>
    opened_cutoff_trial_data Δ (F i) (z i) (ENNReal.ofReal (A i)) (ENNReal.ofReal (E i)) (hC i)
  have hA (i : Fin k) : (OrbitSurface.area (pieceGroup Δ (F i) (z i))).real
      (componentOrbitImage Δ (F i) (z i) ∩ Function.support (φ i)) ≤ A i := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hArea i)
    simpa only [Measure.real_def,ENNReal.toReal_ofReal (hA₀ i)] using h
  exact actual_good_individual_cut_caps_count_from_opened_cutoffs Δ hG hnc F hs hd z hz hDis
    φ hCont hLip hRange hPlateau A E η t hA hE₀ hEnergy hη ht ht4 hB hSmall hTrial

end WP.V5.DenseGeometry
