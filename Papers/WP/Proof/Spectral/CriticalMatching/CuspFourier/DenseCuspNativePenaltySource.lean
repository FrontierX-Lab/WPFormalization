import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativeDirichletComparison
import Papers.WP.Proof.Spectral.Cusps.ActualCuspAtlasCompleteness
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SourceCuspZeroProbability

/-! The actual native infimum at the original WP source lift, including
its exact whole-surface competitor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.DenseCuspZero

open WP WP.External WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedHeat
open WP.V5.Task2.CriticalMoving WP.V5.DenseGeometry
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The rank-zero chamber gives the literal whole surface and its complete
original cusp count, hence exactly the same term in the penalized infimum. -/
theorem native_penalty_region_ratio_of_rank_zero
    (R : NativePenaltyRegion Δ) (h : R.rank = 0) (β : ℝ) :
    R.ratio β = β * (Nat.card (ParabolicCuspClass Δ) : ℝ) / (OrbitSurface.area Δ univ).toReal := by
  classical
  let F := orderedCut Δ R.waist
  let z := GlobalFactory.lift Δ F R.centre
  have hF : F = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨i, _, _⟩ := Finset.mem_image.mp ha
    exact Fin.elim0 (Fin.cast h i)
  have hRegion : R.region = univ := by
    change closure (ambientComponentImage Δ F z) = univ
    rw [hF]
    simp [ambientComponentImage, image_univ_of_surjective (OrbitSurface.projection_surjective Δ)]
  have hCusps : R.cusps = Nat.card (ParabolicCuspClass Δ) := by
    change Nat.card (ParabolicCuspClass (pieceGroup Δ F z)) = _
    rw [hF, pieceGroup_empty]
  unfold NativePenaltyRegion.ratio
  rw [hRegion, hCusps, frontier_univ, measure_empty, ENNReal.toReal_zero, zero_add]

/-- The original labeled cusp atlas is exhaustive on the same lift. -/
theorem original_labelled_atlas_parabolic_cusp_card {G : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry G n) :
    let _ := C.discrete
    let _ := C.free
    Nat.card (ParabolicCuspClass C.lift.group) = n := by
  let := C.discrete
  let := C.free
  let e := Equiv.ofBijective (CuspAtlasCount.cuspClass C.lift.group C.atlas)
    ⟨CuspAtlasCount.cuspClass_injective C.lift.group C.atlas,
      CuspAtlasCount.cuspClass_surjective C.lift.group C.atlas⟩
  exact (Nat.card_congr (C.labels.trans e).symm).trans (Nat.card_fin n)

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} (W : ClassicalWPSource B)

/-- The original whole-surface term has the exact WP topological
normalization. It uses the labeled atlas on this very source lift. -/
theorem source_native_whole_penalty_eq {g n : ℕ} (hs : Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (β : ℝ) :
    let Δ := (sourceLift W g n hs X).group
    β * (Nat.card (ParabolicCuspClass Δ) : ℝ) / (OrbitSurface.area Δ univ).toReal =
      wholeSurfacePenalty g n β := by
  let C := (W.typeData g n hs).sourceCusps X
  let := C.discrete
  let := C.free
  have hC : Nat.card (ParabolicCuspClass C.lift.group) = n :=
    original_labelled_atlas_parabolic_cusp_card C
  have hArea := (liftForward_measurePreserving (B.group g n hs X) C.lift
    (B.geometry g n hs X)).measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ, B.actualArea g n hs X] at hArea
  have hp : 0 ≤ 2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ)) := by
    have ht : (2 : ℝ) < 2 * (g : ℝ) + (n : ℝ) := by exact_mod_cast hs
    exact mul_nonneg (by positivity) (by linarith)
  change β * (Nat.card (ParabolicCuspClass C.lift.group) : ℝ) /
    (OrbitSurface.area C.lift.group univ).toReal = _
  rw [hC, hArea, ENNReal.toReal_ofReal hp]
  rfl

/-- The already proved deterministic (R.2) holds for the source cusp-zero
form itself, before the WP cut-orbit readout of the geodesic infimum. -/
theorem source_cusp_zero_ge_native_penalty (hClassical : CompactCoreDirichletCheegerInput)
    {b : ℝ} (hb : 0 < b) (hSmall : b * Real.exp 1 < 2 * Real.sinh (1 / 4)) :
    ∃ c : ℝ, 0 < c ∧ ∀ {g n : ℕ} (hs : Stable g n)
      (X : G.Moduli g n (fun _ => 0)),
      ENNReal.ofReal (c * min 1 (nativeGeodesicPenaltyInfimum
        (sourceLift W g n hs X).group (b / 2) ^ 2)) ≤ sourceCuspZeroEta W b g n X := by
  obtain ⟨c, hc, hProof⟩ := original_cusp_zero_ge_native_geodesic_penalty hClassical
  refine ⟨c, hc, ?_⟩
  intro g n hs X
  rw [source_cusp_zero_eta_eq W b hs]
  let C := (W.typeData g n hs).sourceCusps X
  let := C.discrete
  let := C.free
  have hFin : OrbitSurface.area C.lift.group univ ≠ ⊤ := by
    change ActualPDE.surfaceArea (sourceLift W g n hs X).group univ ≠ ⊤
    exact measure_ne_top _ _
  exact hProof C hFin b hb hSmall

end WP.V5.Stage1.DenseCuspZero
