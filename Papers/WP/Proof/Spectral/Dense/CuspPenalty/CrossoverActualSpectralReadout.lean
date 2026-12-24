import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverCenteredBudgets
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualIntrinsicCutoffTrials
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualP2SpectralReadout
import Papers.WP.Proof.Geometry.CuspOpeningLiftIndependence

/-! The original P.2 spectral trial on literal native chambers and its
finite-cubic specialization. The count is on the original scaled WP
spectrum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology BigOperators

namespace WP.V5.DenseGeometry

open WP WP.External WP.External.HyperbolicPacking WP.Probability
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.PointPrefix WP.V5.DenseShifts
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.CuspOpening WP.V5.DenseCapCount
universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
  (readout : P2SpectrumReadout W hG)

/-- The actual centered (P.2) trial on any fixed family of disjoint
native caps that have the stated intrinsic cutoff budgets. The
spectral count is on the original A-scaled WP operator. -/
theorem original_p2_prefix_from_native_cutoffs {g n : ℕ} (hg : 1 ≤ g) (hng : 2 ≤ n)
    (hs : Stable g n) (X : G.Moduli g n (fun _ => 0))
    (r : ℕ) (L a e t : ℝ) (M : ℝ≥0)
    (ha : 0 ≤ a) (he : 0 ≤ e) (ht : 0 < t) (ht4 : t < 1/4)
    (htM : supercriticalScale P g n * t ≤ M) :
    let B₀ := A.model g n X
    let l := chosenSourceLift B₀.surface
    let _ : DiscreteTopology l.group := chosenSourceLift_discrete B₀.surface
    let _ : IsCancelSMul l.group ℍ := chosenSourceLift_free B₀.surface
    ∀ (β : Fin n ≃ ParabolicCuspClass l.group)
      (σ : Fin r → Window B₀ 1 L)
      (d : ∀ i : Fin r, Fin (descriptor B₀ (hc g n X) l β (σ i)).components)
      (k : Fin r → ℕ),
    let D := fun i => descriptor B₀ (hc g n X) l β (σ i)
    let F := fun i => MarkedCut.orderedCut l.group (nativeTuple B₀ (hc g n X) l (σ i))
    let z := fun i => nativeMarkedCutChildPoint B₀ (hc g n X) l β (σ i) (d i)
    let Bᵢ := fun i => 2*Real.pi*((k i:ℝ)-1)
    let total := 2*Real.pi*(2*(g:ℝ)-2+(n:ℝ))
    (∀ i, (D i).genus (d i) = 0 ∧ (D i).boundaryCount (d i) = k i + 1) →
    Pairwise (fun i j => Disjoint (ambientComponentImage l.group (F i) (z i))
      (ambientComponentImage l.group (F j) (z j))) →
    (∀ i, HasOpeningCutoff (pieceGroup l.group (F i) (z i))
      (OrbitSurface.projection (pieceGroup l.group (F i) (z i)) '' pieceDomain l.group (F i) (z i))
      (ENNReal.ofReal a) (ENNReal.ofReal e)) →
    (∀ i, 0 < Bᵢ i ∧ (1/2:ℝ)*Bᵢ i ≤ Bᵢ i-a-((∑ j, Bᵢ j)/total)*Bᵢ i ∧
      e ≤ t*((1/2:ℝ)*Bᵢ i)) →
    r ≤ (readout.point g n X).count ℝ≥0 (nnrealPrefixWindow M) := by
  intro B₀ l lDisc lFree β σ d k D F z Bᵢ total hTop hDis hCut hbr
  let _ : DiscreteTopology l.group := lDisc
  let _ : IsCancelSMul l.group ℍ := lFree
  let hc₀ := hc g n X
  let l₁ : SL2Lift (sourceDeck B₀.surface) := sourceLift W g n hs X
  let Δ := l₁.group
  let _ : DiscreteTopology Δ := sourceLift_discrete W g n hs X
  let _ : IsCancelSMul Δ ℍ := sourceLift_free W g n hs X
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea Δ) := sourceLift_finiteArea W g n hs X
  let F₁ (i : Fin r) := MarkedCut.orderedCut Δ (nativeTuple B₀ hc₀ l₁ (σ i))
  have hS (i : Fin r) := MarkedCut.orderedCut_simple Δ (nativeTuple B₀ hc₀ l₁ (σ i))
    (nativeTuple_simple B₀ hc₀ l₁ (σ i))
  have hD (i : Fin r) := MarkedCut.orderedCut_disjoint Δ (nativeTuple B₀ hc₀ l₁ (σ i))
    (nativeTuple_disjoint B₀ hc₀ l₁ (σ i))
  have hOpen (i : Fin r) : cutOpen l.group (F i) = cutOpen Δ (F₁ i) :=
    native_ordered_cut_open_eq_of_lifts B₀ hc₀ l (σ i) l₁
  have hz (i : Fin r) : z i ∈ cutOpen Δ (F₁ i) := hOpen i ▸
    native_marked_cut_child_point_mem B₀ hc₀ l β (σ i) (d i)
  have hDis₁ : Pairwise (fun i j => Disjoint (ambientComponentImage Δ (F₁ i) (z i))
      (ambientComponentImage Δ (F₁ j) (z j))) :=
    native_ordered_chambers_disjoint_of_lifts B₀ hc₀ l l₁ σ z hDis
  have hCut₁ (i : Fin r) : HasOpeningCutoff (pieceGroup Δ (F₁ i) (z i))
      (OrbitSurface.projection (pieceGroup Δ (F₁ i) (z i)) '' pieceDomain Δ (F₁ i) (z i))
      (ENNReal.ofReal a) (ENNReal.ofReal e) :=
    (has_opening_cutoff_identical_cut_open_of_lifts (B.group g n hs X) l l₁ (F i) (F₁ i)
      (z i) (hOpen i) (ENNReal.ofReal a) (ENNReal.ofReal e)).mp (hCut i)
  have hArea (i : Fin r) : (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F₁ i) (z i)) =
      Bᵢ i := by
    have h := native_marked_cut_child_area B₀ hc₀ l β (σ i) (d i)
    change (OrbitSurface.area l.group).real (ambientComponentImage l.group (F i) (z i)) =
      2*Real.pi*(2*((D i).genus (d i):ℝ)+((D i).boundaryCount (d i):ℝ)-2) at h
    have hEq := native_ordered_chamber_area_eq_of_lifts B₀ hc₀ l (σ i) l₁ (z i)
    change (OrbitSurface.area l.group).real (ambientComponentImage l.group (F i) (z i)) =
      (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F₁ i) (z i)) at hEq
    rw [←hEq,h,(hTop i).1,(hTop i).2]
    dsimp only [Bᵢ]
    push_cast
    ring
  have hTot : (ActualPDE.surfaceArea Δ).real univ =
      2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)) := by
    change (ActualPDE.surfaceArea Δ univ).toReal = _
    have h := lift_area_univ (literalFamily W hG g n hs) X
    change ActualPDE.surfaceArea Δ univ = _ at h
    rw [h,B.actualArea,ENNReal.toReal_ofReal]
    have hgR : (1:ℝ) ≤ g := by exact_mod_cast hg
    exact mul_nonneg (by positivity) (by linarith only [hgR,Nat.cast_nonneg (α:=ℝ) n])
  have hPos (i : Fin r) : 0 < (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F₁ i) (z i)) := by
    rw [hArea]
    exact (hbr i).1
  have hSmall (i : Fin r) : (1/2:ℝ) *
      (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F₁ i) (z i)) ≤
      (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F₁ i) (z i))-a-
        ((∑ j, (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F₁ j) (z j)))/
          (ActualPDE.surfaceArea Δ).real univ) *
          (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F₁ i) (z i)) := by
    simp only [hArea,hTot]
    exact (hbr i).2.1
  have hTrial (i : Fin r) : e ≤ t * ((1/2:ℝ) *
      (ActualPDE.surfaceArea Δ).real (ambientComponentImage Δ (F₁ i) (z i))) := by
    rw [hArea]
    exact (hbr i).2.2
  have hnc := actual_source_cusp_not_compact W g n hs X (by omega)
  have hCount := actual_good_individual_cut_caps_count_from_intrinsic_screen Δ (hG g n hs X)
    hnc F₁ hS hD z hz hDis₁ (fun _ => a) (fun _ => e) (1/2) t (fun _ => ha) (fun _ => he)
    hCut₁ (by norm_num) ht ht4 hPos hSmall hTrial
  exact original_p2_scaled_prefix_count W hG readout hg hng hs X r M t ht4 htM hCount

/-- The unscaled Rayleigh threshold from the same original cubic trial. -/
def crossoverTrialThreshold (b Cₑ : ℝ) (g : ℕ) : ℝ :=
  2 * (Cₑ * ((Real.log (crossoverCutoffSize g : ℝ))⁻¹ +
    crossoverCapLength g ^ 2 * (crossoverTileThreshold g + 2 + b⁻¹))) /
      (Real.pi * crossoverCutoffSize g)

/-- Disjoint accepted caps in the original cubic band force the desired
rank into any moving window containing the actual scaled trial bound. -/
theorem original_cubic_p2_prefix_from_native_cutoffs (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0 < c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (b Cₐ Cₑ : ℝ) (hb : 0 < b) (hA : 0 ≤ Cₐ) (hE : 0 < Cₑ)
    (r : ℕ) (M : ℕ → ℝ≥0)
    (hM : ∀ᶠ g in atTop,
      supercriticalScale P g (n g) * crossoverTrialThreshold b Cₑ g ≤ (M g : ℝ)) :
    ∀ᶠ g in atTop, ∀ (X : G.Moduli g (n g) (fun _ => 0)),
      let B₀ := A.model g (n g) X
      let l := chosenSourceLift B₀.surface
      let _ : DiscreteTopology l.group := chosenSourceLift_discrete B₀.surface
      let _ : IsCancelSMul l.group ℍ := chosenSourceLift_free B₀.surface
      let L := crossoverCapLength g
      let K : ℝ := crossoverCutoffSize g
      let Y := crossoverTileThreshold g + 2 + b⁻¹
      let a := ENNReal.ofReal (Cₐ * (Real.sqrt K + L))
      let e := ENNReal.ofReal (Cₑ * ((Real.log K)⁻¹ + L^2*Y))
      ∀ (β : Fin (n g) ≃ ParabolicCuspClass l.group)
        (σ : Fin r → Window B₀ 1 L)
        (d : ∀ i : Fin r, Fin (descriptor B₀ (hc g (n g) X) l β (σ i)).components)
        (k : Fin r → ℕ),
      let D := fun i => descriptor B₀ (hc g (n g) X) l β (σ i)
      let F := fun i => MarkedCut.orderedCut l.group (nativeTuple B₀ (hc g (n g) X) l (σ i))
      let z := fun i => nativeMarkedCutChildPoint B₀ (hc g (n g) X) l β (σ i) (d i)
      (∀ i, crossoverCutoffSize g ≤ k i ∧ k i ≤ 2*crossoverCutoffSize g) →
      (∀ i, (D i).genus (d i) = 0 ∧ (D i).boundaryCount (d i) = k i + 1) →
      Pairwise (fun i j => Disjoint (ambientComponentImage l.group (F i) (z i))
        (ambientComponentImage l.group (F j) (z j))) →
      (∀ i, HasOpeningCutoff (pieceGroup l.group (F i) (z i))
        (OrbitSurface.projection (pieceGroup l.group (F i) (z i)) '' pieceDomain l.group (F i) (z i)) a e) →
      r ≤ (readout.point g (n g) X).count ℝ≥0 (nnrealPrefixWindow (M g)) := by
  have hBudgets := crossover_centered_trial_budgets P n hn c hcubic₀ hcubic
    b Cₐ Cₑ hb hA hE r 1 zero_lt_one
  filter_upwards [hBudgets,hM,eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hBudget htM hg hng
  intro X B₀ l lDisc lFree L K Y a' e' β σ d k D F z hBand hTop hDis hCut
  let _ : DiscreteTopology l.group := lDisc
  let _ : IsCancelSMul l.group ℍ := lFree
  let a := Cₐ * (Real.sqrt K + L)
  let e := Cₑ * ((Real.log K)⁻¹ + L^2*Y)
  let t := 2*e/(Real.pi*K)
  let Bᵢ := fun i => 2*Real.pi*((k i:ℝ)-1)
  obtain ⟨ha,he,ht,ht4,_,hR⟩ := hBudget
  have hbr := hR k hBand
  have hs : Stable g (n g) := by unfold Stable; omega
  exact original_p2_prefix_from_native_cutoffs W hG readout hg hng hs X r L a e t (M g)
    ha he ht ht4 htM β σ d k hTop hDis hCut hbr

end WP.V5.DenseGeometry
