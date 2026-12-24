import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedRootMass
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualBoundaryHalfTrimmedArea
import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeBoundarySlots.Source

/-! The exact trimmed planar branch mass in the original cut incidence and
original edge lengths. Each incident slot contributes one physical half. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped UpperHalfPlane MatrixGroups ENNReal
open Set MeasureTheory

namespace WP.V5.Stage1.PruningTrimmedLengths

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.OriginalNativeBoundarySlots
open WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.SourceBranchArea

/-- The two original slots are included once each when both endpoints of an
internal edge lie in the planar side. -/
def planarBranchTrimmedMassFromLengths {n k : ℕ} (D : MulticurveCutData n k)
    (U : Finset (Fin D.components)) (b : ℝ) (ell : Fin k → ℝ) : ℝ :=
  2 * Real.pi * (((D.cuspSet U).card : ℝ) - 1) -
    ∑ v ∈ U, ∑ s : {s : Fin k × Fin 2 // D.edgeVertex s = v},
      Real.sqrt (b ^ 2 - (ell s.val.1) ^ 2)

theorem continuous_planarBranchTrimmedMassFromLengths {n k : ℕ} (D : MulticurveCutData n k)
    (U : Finset (Fin D.components)) (b : ℝ) :
    Continuous (planarBranchTrimmedMassFromLengths D U b) := by
  unfold planarBranchTrimmedMassFromLengths
  apply continuous_const.sub
  apply continuous_finsetSum
  intro v _
  apply continuous_finsetSum
  intro s _
  exact Real.continuous_sqrt.comp (continuous_const.sub ((continuous_apply s.val.1).pow 2))

/-- The original trimmed mass of one cut vertex, including its genus,
cusps, and both slots of any incident self-edge. -/
def trimmedVertexMassFromLengths {n k : ℕ} (D : MulticurveCutData n k)
    (c : Fin D.components) (b : ℝ) (ell : Fin k → ℝ) : ℝ :=
  2 * Real.pi * (2 * (D.genus c : ℝ) + (D.boundaryCount c : ℝ) - 2) -
    ∑ s : {s : Fin k × Fin 2 // D.edgeVertex s = c}, Real.sqrt (b ^ 2 - (ell s.val.1) ^ 2)

theorem continuous_trimmedVertexMassFromLengths {n k : ℕ} (D : MulticurveCutData n k)
    (c : Fin D.components) (b : ℝ) : Continuous (trimmedVertexMassFromLengths D c b) := by
  unfold trimmedVertexMassFromLengths
  apply continuous_const.sub
  apply continuous_finsetSum
  intro s _
  exact Real.continuous_sqrt.comp (continuous_const.sub ((continuous_apply s.val.1).pow 2))

universe u v w z
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance trimmedLengthsDiscrete : DiscreteTopology l.group :=
  source_lift_discrete (B).surface l
local instance trimmedLengthsFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple
  (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint
  (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀

/-- The exact removed area on the original marked component, with both
physical sides indexed by their original incidence. -/
theorem original_component_removed_area_eq_incidence_half_sum
    (c : Fin (T.cut o).components) (p : ℍ) (hp : p ∈ cutOpen l.group F)
    (e : SameImageCompletionData (Q p hp) (R c)) (b : ℝ)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hlen : ∀ i, H.length (κ i) < b) :
    canonicalArea (pieceGroup l.group F p) (pieceDomain l.group F p)
        ((closedPieceAmbientMap l.group F p) ⁻¹' actualRemovedCollars l.group F b) =
      ∑ s : {s : Fin k × Fin 2 // (T.cut o).edgeVertex s = c},
        ENNReal.ofReal (Real.sqrt (b ^ 2 - H.length (κ s.val.1) ^ 2)) := by
  classical
  have hF : ∀ d ∈ F, Classes.length l.group d < b := by
    intro d hd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (κ i))) < b
    rw [primitiveEquiv_length, A.length_eq]
    exact hlen i
  rw [actual_piece_removed_area_eq_boundary_half_sum l.group F HS HD p hp b hF hsmall,
    ← native_boundary_tsum_reindex A T AC Cuts o X κ hκ l c p hp e]
  simp only [tsum_fintype]
  apply Finset.sum_congr rfl
  intro s _
  rw [nativeBoundaryEquiv_period A T AC Cuts o X κ hκ l c p hp e]
  simp only [Equiv.apply_symm_apply]

set_option maxHeartbeats 500000 in
-- The Gauss--Bonnet and exact half-collar identities use the same original vertex.
/-- The exact trimmed canonical-area mass of any original component,
including the genus root, depends only on the marked length vector. -/
theorem original_native_trimmed_vertex_mass_eq_lengths
    (c : Fin (T.cut o).components) (p : ℍ) (hp : p ∈ cutOpen l.group F)
    (hY : sourceImage B hc l F p = (R c).point '' intrinsicInterior (R c).model)
    (e : SameImageCompletionData (Q p hp) (R c)) (b : ℝ)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hlen : ∀ j, H.length (κ j) < b) :
    (canonicalArea (pieceGroup l.group F p) (pieceDomain l.group F p)
        ((closedPieceAmbientMap l.group F p) ⁻¹' actualTrimmedAmbient l.group F b)).toReal =
      trimmedVertexMassFromLengths (T.cut o) c b (fun j => H.length (κ j)) := by
  classical
  let μ := canonicalArea (pieceGroup l.group F p) (pieceDomain l.group F p)
  let trimmed := (closedPieceAmbientMap l.group F p) ⁻¹' actualTrimmedAmbient l.group F b
  let removed := (closedPieceAmbientMap l.group F p) ⁻¹' actualRemovedCollars l.group F b
  let loss := ∑ s : {s : Fin k × Fin 2 // (T.cut o).edgeVertex s = c},
    Real.sqrt (b ^ 2 - H.length (κ s.val.1) ^ 2)
  have hχ : ((R c).model.negativeEuler : ℝ) =
      2 * ((T.cut o).genus c : ℝ) + ((T.cut o).boundaryCount c : ℝ) - 2 := by
    have hn : (R c).model.negativeEuler + 2 =
        2 * (T.cut o).genus c + (T.cut o).boundaryCount c := by
      rw [original_boundaryCount_eq_model A T o X κ hκ (Cuts.cut o X κ hκ) c,
        ← (Cuts.cut o X κ hκ).genus_eq c]
      have he := (R c).model.euler_eq
      omega
    have hr : ((R c).model.negativeEuler : ℝ) + 2 =
        2 * ((T.cut o).genus c : ℝ) + ((T.cut o).boundaryCount c : ℝ) := by exact_mod_cast hn
    linarith only [hr]
  let full := 2 * Real.pi * (((R c).model.negativeEuler : ℝ))
  have hFull : μ univ = ENNReal.ofReal full :=
    (original_component_native_area A T AC Cuts o X κ hκ l c p hp hY).trans
      (R c).model.gauss_bonnet
  have hfin : μ univ ≠ ⊤ := by rw [hFull]; exact ENNReal.ofReal_ne_top
  have htrim : μ trimmed ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
  have hrem : μ removed = ENNReal.ofReal loss := by
    unfold loss
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _)]
    exact original_component_removed_area_eq_incidence_half_sum A T AC Cuts o X κ hκ l
      c p hp e b hsmall hlen
  have hm : MeasurableSet removed :=
    (actualRemovedCollars_open l.group F b).measurableSet.preimage
      (closedPieceAmbientMap_continuous l.group F p).measurable
  have hcompl : removedᶜ = trimmed := rfl
  have hbal := measure_add_measure_compl (μ := μ) hm
  rw [hrem, hcompl, hFull] at hbal
  have hreal := congrArg ENNReal.toReal hbal
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top htrim,
    ENNReal.toReal_ofReal (show 0 ≤ loss by
      exact Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)),
    ENNReal.toReal_ofReal (show 0 ≤ full by dsimp [full]; positivity)] at hreal
  unfold trimmedVertexMassFromLengths
  rw [← hχ]
  change (μ trimmed).toReal = full - loss
  linarith only [hreal]

set_option maxHeartbeats 800000 in
-- The marked source objects reduce through the native cut data.
/-- The original physical trimmed mass used for retention is a continuous
function of its fixed orbit type and original length vector. -/
theorem original_native_planar_trimmed_branch_mass_eq_lengths
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (i : Fin k) (U : Finset (Fin (T.cut o).components))
    (hside : (T.cut o).IsSide i U) (hgen : (T.cut o).SideGenus U 0)
    (b : ℝ) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hlen : ∀ j, H.length (κ j) < b) :
    nativeSideMass A T AC o X κ l p U (actualTrimmedAmbient l.group F b) =
      planarBranchTrimmedMassFromLengths (T.cut o) U b (fun j => H.length (κ j)) := by
  classical
  obtain ⟨e⟩ := same_caller_native_completions A T AC Cuts o X κ hκ l p hp hY
  let μ c := canonicalArea (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
  let trimmed c := (closedPieceAmbientMap l.group F (p c)) ⁻¹' actualTrimmedAmbient l.group F b
  let removed c := (closedPieceAmbientMap l.group F (p c)) ⁻¹' actualRemovedCollars l.group F b
  let loss c := ∑ s : {s : Fin k × Fin 2 // (T.cut o).edgeVertex s = c},
    Real.sqrt (b ^ 2 - H.length (κ s.val.1) ^ 2)
  let full := 2 * Real.pi * ((((T.cut o).cuspSet U).card : ℝ) - 1)
  have hloss_nonneg c : 0 ≤ loss c :=
    Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hsumloss_nonneg : 0 ≤ ∑ c ∈ U, loss c :=
    Finset.sum_nonneg (fun c _ => hloss_nonneg c)
  have hrem c : μ c (removed c) = ENNReal.ofReal (loss c) := by
    unfold loss
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _)]
    exact original_component_removed_area_eq_incidence_half_sum A T AC Cuts o X κ hκ l
      c (p c) (hp c) (e c) b hsmall hlen
  have hcompl c : (removed c)ᶜ = trimmed c := rfl
  have hbal c : μ c univ = μ c (trimmed c) + ENNReal.ofReal (loss c) := by
    have hm : MeasurableSet (removed c) :=
      (actualRemovedCollars_open l.group F b).measurableSet.preimage
        (closedPieceAmbientMap_continuous l.group F (p c)).measurable
    have hh := measure_add_measure_compl (μ := μ c) hm
    rw [hcompl c, hrem c] at hh
    exact hh.symm.trans (add_comm _ _)
  have hfull := original_native_planar_branch_area A T AC Cuts o X κ hκ l p hp hY i U hside hgen
  have htrim_ne_top : (∑ c ∈ U, μ c (trimmed c)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfull.2 (actualTrimmedAmbient l.group F b))
  have heq : ENNReal.ofReal full = (∑ c ∈ U, μ c (trimmed c)) +
      ENNReal.ofReal (∑ c ∈ U, loss c) := by
    calc
      _ = ∑ c ∈ U, μ c univ := hfull.1.symm
      _ = ∑ c ∈ U, (μ c (trimmed c) + ENNReal.ofReal (loss c)) :=
        Finset.sum_congr rfl (fun c _ => hbal c)
      _ = _ := by
        rw [Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg (fun c _ => hloss_nonneg c)]
  have hcard : (2 : ℝ) ≤ (((T.cut o).cuspSet U).card : ℝ) := by
    have h := LogCuspBudget.planar_side_vertex_budget (T.cut o) (T.cut_stable o) i U hside hgen
    have hpos := Finset.card_pos.mpr hside.1
    exact_mod_cast (show 2 ≤ ((T.cut o).cuspSet U).card by omega)
  have hfull_nonneg : 0 ≤ full :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by linarith only [hcard]))
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal hfull_nonneg,
    ENNReal.toReal_add htrim_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hsumloss_nonneg] at hreal
  change (∑ c ∈ U, μ c (trimmed c)).toReal = full - ∑ c ∈ U, loss c
  linarith only [hreal]

end WP.V5.Stage1.PruningTrimmedLengths
