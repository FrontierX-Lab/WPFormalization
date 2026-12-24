import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualOpenedCapTransport

/-! The genuine cap cutoffs supplied by O.2 are inserted into the
original P.2 mean-zero variational count, through the actual cut
subgroups and their same-quotient area and energy formulas. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology BigOperators

namespace WP.V5.DenseGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)
open WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral

/-- Each cap may come from its own actual finite cut. Pairwise disjoint
ambient interiors suffice for the common centered mass and energy
comparison, with no choice of waist coordinates shared between caps. -/
theorem actual_good_individual_cut_caps_count_from_opened_cutoffs
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Δ)]
    (hG : GraphSingleValued (closedDifferentialGraph Δ))
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Δ)))
    {k : ℕ} (F : Fin k → Finset (Classes.Primitive Δ))
    (hs : ∀ i, ∀ c ∈ F i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ i, ∀ c ∈ F i, ∀ d ∈ F i, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen Δ (F i))
    (hDis : Pairwise fun i j => Disjoint (ambientComponentImage Δ (F i) (z i))
      (ambientComponentImage Δ (F j) (z j)))
    (φ : ∀ i, OrbitSurface (pieceGroup Δ (F i) (z i)) → ℝ)
    (hCont : ∀ i, Continuous (φ i))
    (hLip : ∀ i, LocallyLipschitzOn upperPlane (originalRealLift (pieceGroup Δ (F i) (z i)) (φ i)))
    (hRange : ∀ i q, φ i q ∈ Icc (0:ℝ) 1)
    (hPlateau : ∀ i, ∃ T : Set (OrbitSurface (pieceGroup Δ (F i) (z i))), IsOpen T ∧
      (∀ x ∈ frontier (pieceDomain Δ (F i) (z i)), OrbitSurface.projection (pieceGroup Δ (F i) (z i)) x ∈ T) ∧
      EqOn (φ i) 1 T)
    (A E : Fin k → ℝ) (η t : ℝ)
    (hA : ∀ i, (OrbitSurface.area (pieceGroup Δ (F i) (z i))).real
      (componentOrbitImage Δ (F i) (z i) ∩ Function.support (φ i)) ≤ A i)
    (hE₀ : ∀ i, 0 ≤ E i)
    (hE : ∀ i, weakEnergy (pieceGroup Δ (F i) (z i)) (fun q => (φ i q:ℂ)) ≤ ENNReal.ofReal (E i))
    (hη : 0 < η) (ht : 0 < t) (ht4 : t < 1/4)
    (hB : ∀ i, 0 < (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F i) (z i)))
    (hSmall : ∀ i, η * (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F i) (z i)) ≤
      (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F i) (z i)) - A i -
      ((∑ j, (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F j) (z j))) /
        (ActualPDE.surfaceArea Δ).real univ) *
      (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F i) (z i)))
    (hTrial : ∀ i, E i ≤ t * (η * (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F i) (z i)))) :
    (k : ℝ≥0∞) ≤ pointSpectralMeasure (laplacian Δ hG) (Ioc 0 t) := by
  let S (i : Fin k) := ambientComponentImage Δ (F i) (z i)
  let f (i : Fin k) := openedCapAmbientCutoff Δ (F i) (z i) (φ i)
  choose T hT hTB hTOne using hPlateau
  choose W hW hFront hOne using fun i => exists_opened_cap_ambient_collar Δ (F i) (z i) (hz i)
    (hs i) (hd i) (φ i) (T i) (hT i) (hTB i) (hTOne i)
  choose gx gy hGradient _ hEnergy using fun i => opened_cap_ambient_trial_weak_energy Δ (F i) (z i) (hz i)
    (φ i) (hLip i) (W i) (hW i) (hFront i) (hOne i)
  have hMeas (i : Fin k) : Measurable (f i) :=
    (continuous_opened_cap_ambient_cutoff Δ (F i) (z i) (φ i) (hCont i) (W i)
      (hW i) (hFront i) (hOne i)).measurable
  have hCollar (i : Fin k) (q : OrbitSurface Δ) (hq : q ∈ S i ∩ W i) : f i q = 1 :=
    opened_cap_ambient_cutoff_eq_one_on_collar Δ (F i) (z i) (φ i) (W i) (hOne i) hq.2
  have hBounds (i : Fin k) (q : OrbitSurface Δ) (_hq : q ∈ S i) : 0 ≤ f i q ∧ f i q ≤ 1 :=
    opened_cap_ambient_cutoff_range Δ (F i) (z i) (φ i) (hRange i) q
  have hDeriv (i : Fin k) : WeakGradientOn (capPlaneDomain Δ (S i))
      (planeLift Δ (capTrial (S i) (f i))) (gx i) (gy i) :=
    weakGradientOn_mono inter_subset_left (hGradient i)
  have hArea (i : Fin k) : (ActualPDE.surfaceArea Δ).real (S i ∩ Function.support (f i)) ≤ A i := by
    have hh := congrArg ENNReal.toReal
      (opened_cap_ambient_cutoff_support_area Δ (F i) (z i) (φ i) (hCont i))
    exact hh.trans_le (hA i)
  exact actual_good_disjoint_caps_count Δ hG hnc S W (fun i => ambientComponentImage_open Δ (F i) (z i))
    hW hFront hDis f hMeas hCollar hBounds gx gy hDeriv A E η t hB hη ht ht4 hArea hSmall hE₀
    (fun i => (hEnergy i).trans (hE i)) hTrial

/-- The only function inputs are the cutoffs on the intrinsic actual
cap groups. No ambient transplant, weak-extension, combination, or
boundary matching across distinct caps is assumed. -/
theorem actual_good_cut_caps_count_from_opened_cutoffs
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Δ)]
    (hG : GraphSingleValued (closedDifferentialGraph Δ))
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Δ)))
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    {k : ℕ} (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen Δ F)
    (hDis : Pairwise fun i j => Disjoint (ambientComponentImage Δ F (z i))
      (ambientComponentImage Δ F (z j)))
    (φ : ∀ i, OrbitSurface (pieceGroup Δ F (z i)) → ℝ)
    (hCont : ∀ i, Continuous (φ i))
    (hLip : ∀ i, LocallyLipschitzOn upperPlane (originalRealLift (pieceGroup Δ F (z i)) (φ i)))
    (hRange : ∀ i q, φ i q ∈ Icc (0:ℝ) 1)
    (hPlateau : ∀ i, ∃ T : Set (OrbitSurface (pieceGroup Δ F (z i))), IsOpen T ∧
      (∀ x ∈ frontier (pieceDomain Δ F (z i)), OrbitSurface.projection (pieceGroup Δ F (z i)) x ∈ T) ∧
      EqOn (φ i) 1 T)
    (A E : Fin k → ℝ) (η t : ℝ)
    (hA : ∀ i, (OrbitSurface.area (pieceGroup Δ F (z i))).real
      (componentOrbitImage Δ F (z i) ∩ Function.support (φ i)) ≤ A i)
    (hE₀ : ∀ i, 0 ≤ E i)
    (hE : ∀ i, weakEnergy (pieceGroup Δ F (z i)) (fun q => (φ i q:ℂ)) ≤ ENNReal.ofReal (E i))
    (hη : 0 < η) (ht : 0 < t) (ht4 : t < 1/4)
    (hB : ∀ i, 0 < (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ F (z i)))
    (hSmall : ∀ i, η * (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ F (z i)) ≤
      (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ F (z i)) - A i -
      ((∑ j, (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ F (z j))) /
        (ActualPDE.surfaceArea Δ).real univ) *
      (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ F (z i)))
    (hTrial : ∀ i, E i ≤ t * (η * (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ F (z i)))) :
    (k : ℝ≥0∞) ≤ pointSpectralMeasure (laplacian Δ hG) (Ioc 0 t) := by
  exact actual_good_individual_cut_caps_count_from_opened_cutoffs Δ hG hnc (fun _ => F)
    (fun _ => hs) (fun _ => hd) z hz hDis φ hCont hLip hRange hPlateau A E η t
    hA hE₀ hE hη ht ht4 hB hSmall hTrial

end WP.V5.DenseGeometry
