import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverActualSpectralReadout
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SubcubicCenteredBudgets

/-! The original subcubic P.2 trial on compact-mark native caps. -/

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
open WP.V5.CuspOpening WP.V5.DenseCapCount WP.V5.DenseScales
universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
  (readout : P2SpectrumReadout W hG)

/-- A fixed family of disjoint [1,2]-marked native caps with the physical
opening cutoffs forces that many positive A-scaled eigenvalues into
every fixed positive prefix, for the original subcubic scale. -/
theorem original_subcubic_p2_prefix_from_native_cutoffs (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hCollapse : CollapseWindow n) (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (R b Cₐ Cₑ : ℝ) (hR : 0 ≤ R) (hb : 0 < b) (hA : 0 ≤ Cₐ) (hE : 0 < Cₑ)
    (r : ℕ) (M : ℝ≥0) (hM : 0 < M) :
    ∀ᶠ g in atTop, ∀ (X : G.Moduli g (n g) (fun _ => 0)),
      let B₀ := A.model g (n g) X
      let l := chosenSourceLift B₀.surface
      let _ : DiscreteTopology l.group := chosenSourceLift_discrete B₀.surface
      let _ : IsCancelSMul l.group ℍ := chosenSourceLift_free B₀.surface
      let L := 2*R*(denseCollapseCutoffs P g (n g)).2.1
      let K := (denseCollapseCutoffs P g (n g)).1
      let Y := (denseCollapseCutoffs P g (n g)).2.2 + 2 + b⁻¹
      let a := ENNReal.ofReal (Cₐ * (Real.sqrt K + L))
      let e := ENNReal.ofReal (Cₑ * ((Real.log K)⁻¹ + L^2*Y))
      ∀ (β : Fin (n g) ≃ ParabolicCuspClass l.group)
        (σ : Fin r → Window B₀ 1 L)
        (d : ∀ i : Fin r, Fin (descriptor B₀ (hc g (n g) X) l β (σ i)).components)
        (k : Fin r → ℕ),
      let D := fun i => descriptor B₀ (hc g (n g) X) l β (σ i)
      let F := fun i => MarkedCut.orderedCut l.group (nativeTuple B₀ (hc g (n g) X) l (σ i))
      let z := fun i => nativeMarkedCutChildPoint B₀ (hc g (n g) X) l β (σ i) (d i)
      (∀ i, capMark g (n g) (k i) ∈ Icc (1:ℝ) 2) →
      (∀ i, (D i).genus (d i) = 0 ∧ (D i).boundaryCount (d i) = k i + 1) →
      Pairwise (fun i j => Disjoint (ambientComponentImage l.group (F i) (z i))
        (ambientComponentImage l.group (F j) (z j))) →
      (∀ i, HasOpeningCutoff (pieceGroup l.group (F i) (z i))
        (OrbitSurface.projection (pieceGroup l.group (F i) (z i)) '' pieceDomain l.group (F i) (z i)) a e) →
      r ≤ (readout.point g (n g) X).count ℝ≥0 (nnrealPrefixWindow M) := by
  have hm : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
  have hBudgets := subcubic_centered_trial_budgets P n hn hCollapse hsub R b Cₐ Cₑ hR hb hA hE r M hm
  filter_upwards [hBudgets,eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hBudget hg hng
  intro X B₀ l lDisc lFree L K Y a' e' β σ d k D F z hBand hTop hDis hCut
  let _ : DiscreteTopology l.group := lDisc
  let _ : IsCancelSMul l.group ℍ := lFree
  let a := Cₐ * (Real.sqrt K + L)
  let e := Cₑ * ((Real.log K)⁻¹ + L^2*Y)
  let t := e/(Real.pi*K)
  obtain ⟨ha,he,ht,ht4,htM,hCompare⟩ := hBudget
  have hbr := hCompare k hBand
  have hs : Stable g (n g) := by unfold Stable; omega
  exact original_p2_prefix_from_native_cutoffs W hG readout hg hng hs X r L a e t M
    ha he ht ht4 htM β σ d k hTop hDis hCut hbr

end WP.V5.DenseGeometry
