import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningWeakBounds
import Papers.WP.Proof.Spectral.Supercritical.RetainedCapBudget.Mass
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRoot

/-! The two (M.5) trace estimates on the original weak form domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology BigOperators

namespace WP.V5.Stage1.PruningCutTreeBasic

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.ActualCoreMean
open WP.V5.Spectral.GeneralCuspNorm WP.V5.DenseSpectral.ActualDualEnergy
open WP.V5.Stage1.ActualWeightedCoreTrace WP.V5.Stage1.OriginalNativeSidePairs
open WP.V5.Stage1.OriginalCollarEnergy

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance weakWeightedTraceDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance weakWeightedTraceFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀
  (physicalCut_simple A T AC o X κ hκ) (physicalCut_disjoint A T AC o X κ hκ)

/-- An untrimmed root-branch area bound controls the trimmed weights in (M.5).
The errors are those from the same pair of endpoint observations on each edge. -/
theorem original_weighted_cut_error_of_root_area
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (R i).point '' intrinsicInterior (R i).model)
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i)) (hgen : ∀ i, (T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (hroot : ∀ i, root ∉ side i)
    (areaBound : ℝ) (ha₀ : 0 ≤ areaBound)
    (ha : ∀ i, ((T.cut o).edgeVertex (i,0) = root ∨ (T.cut o).edgeVertex (i,1) = root) →
      RetainedCapBudget.nativeSideMass A T AC o X κ l p (side i) univ ≤ areaBound)
    (b : ℝ) (err : Fin k × Fin 2 → ℝ) (herr : ∀ s, 0 ≤ err s)
    (traceBound : ℝ) (htrace : (∑ s, err s) ≤ traceBound) :
    (∑ i : Fin k, RetainedCapBudget.nativeSideMass A T AC o X κ l p (side i)
      (actualTrimmedAmbient l.group F b) * (err (i,0) + err (i,1))) ≤ areaBound * traceBound := by
  classical
  let W := fun i => RetainedCapBudget.nativeSideMass A T AC o X κ l p (side i)
    (actualTrimmedAmbient l.group F b)
  have hW (i : Fin k) : W i ≤ areaBound := by
    obtain ⟨j, ⟨hj, hij⟩, _⟩ := WP.V5.EndpointCuts.side_subset_root_branch
      (T.cut o) (T.cut_connected o) root side hside hroot i
    refine le_trans ?_ (ha j hj)
    obtain ⟨hArea, _⟩ := SourceBranchArea.original_native_planar_branch_area
      A T AC Cuts o X κ hκ l p hp hY j (side j) (hside j) (hgen j)
    unfold W RetainedCapBudget.nativeSideMass
    simp only [Set.preimage_univ]
    apply ENNReal.toReal_mono (by rw [hArea]; exact ENNReal.ofReal_ne_top)
    refine (Finset.sum_le_sum (fun c _ => measure_mono (subset_univ _))).trans ?_
    exact Finset.sum_le_sum_of_subset hij
  change (∑ i : Fin k, W i * (err (i,0) + err (i,1))) ≤ _
  calc
    _ = ∑ s : Fin k × Fin 2, W s.1 * err s := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, mul_add]
    _ ≤ ∑ s : Fin k × Fin 2, areaBound * err s :=
      Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_right (hW s.1) (herr s))
    _ = areaBound * (∑ s : Fin k × Fin 2, err s) := (Finset.mul_sum _ _ _).symm
    _ ≤ areaBound * traceBound := mul_le_mul_of_nonneg_left htrace ha₀

set_option maxHeartbeats 900000 in
/-- The two sums in (M.5) on the original weak form domain, using the same
physical traces. The weights are the actual trimmed masses of planar
descendant sides. Their bound follows from the untrimmed areas of
the root-adjacent branches. -/
theorem original_weak_tree_trace_and_weighted_trace
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (R i).point '' intrinsicInterior (R i).model)
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i)) (hgen : ∀ i, (T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (hroot : ∀ i, root ∉ side i)
    (areaBound : ℝ) (ha₀ : 0 ≤ areaBound)
    (ha : ∀ i, ((T.cut o).edgeVertex (i,0) = root ∨ (T.cut o).edgeVertex (i,1) = root) →
      RetainedCapBudget.nativeSideMass A T AC o X κ l p (side i) univ ≤ areaBound)
    (b : ℝ) (hb₀ : 0 < b) (hb : ∀ i, H.length (κ i) < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hgap : ∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
      (pieceDomain l.group F (p i)) (pieceDomain_interior_nonempty l.group F (p i) (hp i)) γ)
    (f : OrbitSurface l.group → ℂ) (hf : MemLp f 2 (OrbitSurface.area l.group))
    (hE : weakEnergy l.group f < ⊤) :
    let q := originalCutClassEquiv A T AC o X κ hκ l
    let r := fun i => physicalTrimmingRadius (H.length (κ i)) b
    let a := ambientCoreMeanMap A T AC o X κ l p hp b (hf.toLp f)
    let E := (weakEnergy l.group f).toReal
    let W := fun i => RetainedCapBudget.nativeSideMass A T AC o X κ l p (side i)
      (actualTrimmedAmbient l.group F b)
    ∃ e : ∀ i, SameImageCompletionData (Q (p i) (hp i)) (R i),
    ∃ (gₓ gᵧ : Fin k → Plane → ℂ) (qL qR : Fin k → ℝ → ℂ),
      (∀ i, hasCylinderH1Traces (-r i) (r i)
        (originalPrimitivePullback l.group (q i).val f) (gₓ i) (gᵧ i) (qL i) (qR i)) ∧
      let u := fun s : Fin k × Fin 2 =>
        ∫ t, (if originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b s = -r s.1
          then qL s.1 t else qR s.1 t) ∂circleMeasure
      let err := fun s => ‖u s - a ((T.cut o).edgeVertex s)‖ ^ 2
      (∑ s : Fin k × Fin 2, err s) ≤ (10 / (b * γ)) * E ∧
      (∑ i : Fin k, W i * (err (i,0) + err (i,1))) ≤ (10 * areaBound / (b * γ)) * E := by
  classical
  dsimp only
  obtain ⟨e, gx, gy, qL, qR, ht, _, htrace, _⟩ :=
    original_q8_on_weak A T AC Cuts o X κ hκ l p hp hY b hb₀ hb hsmall hG γ hγ hγ₁ hgap f hf hE
  refine ⟨e, gx, gy, qL, qR, ht, htrace, ?_⟩
  let r := fun i => physicalTrimmingRadius (H.length (κ i)) b
  let a := ambientCoreMeanMap A T AC o X κ l p hp b (hf.toLp f)
  let E := (weakEnergy l.group f).toReal
  let W := fun i => RetainedCapBudget.nativeSideMass A T AC o X κ l p (side i)
    (actualTrimmedAmbient l.group F b)
  let u := fun s : Fin k × Fin 2 =>
    ∫ t, (if originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b s = -r s.1
      then qL s.1 t else qR s.1 t) ∂circleMeasure
  let err := fun s => ‖u s - a ((T.cut o).edgeVertex s)‖ ^ 2
  change (∑ i : Fin k, W i * (err (i,0) + err (i,1))) ≤ _
  calc
    _ ≤ areaBound * ((10 / (b * γ)) * E) :=
      original_weighted_cut_error_of_root_area A T AC Cuts o X κ hκ l p hp hY side hside hgen
        root hroot areaBound ha₀ ha b err (fun _ => sq_nonneg _) _ htrace
    _ = _ := by ring

end WP.V5.Stage1.PruningCutTreeBasic
