import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningHighRetainedLeaf
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedPairCount
import Papers.WP.Proof.Geometry.ActualPieceCollarIncidence.ActualPieceTrimmedMassPositive

/-! The marked planar-leaf moment controls the geometric trace expression
with the actual trimmed masses and physical collar conductances. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w z

open Set MeasureTheory
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PruningAttachment
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.RootLeafIsolation WP.RandomGeometry
open WP.V5.Stage1.NestedPlanarOrbits

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (ho : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance leafDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance leafFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "pieces" => CutComponentRealization.piece (Cuts.cut o X κ ho)

set_option maxHeartbeats 1500000 in
-- The native chamber mass and finite-area lemmas reduce through the transport.
/-- Each true original planar cap retains a uniform proportion of its full
area after the simultaneous physical collar trimming. -/
theorem native_trimmed_planar_cap_mass_lower
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (e : Fin k) (U : Finset (Fin (T.cut o).components))
    (hside : (T.cut o).IsSide e U) (hgen : (T.cut o).SideGenus U 0)
    (b δ : ℝ) (hb : 0 ≤ b) (hδ : δ ≤ b / 4) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hlen : ∀ f, H.length (κ f) ≤ δ) :
    (1 - 3 * b / Real.pi) * (2 * Real.pi * ((((T.cut o).cuspSet U).card : ℝ) - 1)) ≤
      nativeSideMass A T AC o X κ l p U (actualTrimmedAmbient l.group F b) := by
  classical
  have hs := PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l F₀
    (physicalCut_simple A T AC o X κ ho)
  have hd := PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l F₀
    (physicalCut_disjoint A T AC o X κ ho)
  have hf := source_lift_finite_area (B).surface hc l
  have hlength : ∀ c ∈ F, Classes.length l.group c < b := by
    intro c h
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp h
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hγ
    simp only [Equiv.toEmbedding_apply]
    rw [CoherentLift.primitiveEquiv_length, A.length_eq]
    linarith [H.length_pos (κ f), hlen f]
  let μ (c : Fin (T.cut o).components) :=
    ConvexDomain.canonicalArea (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
  let K := actualTrimmedAmbient l.group F b
  let Z (c : Fin (T.cut o).components) := (closedPieceAmbientMap l.group F (p c)) ⁻¹' K
  have hμ (c : Fin (T.cut o).components) : μ c univ ≠ ⊤ :=
    (finiteCutQuotientSurface l.group hf F hs hd (p c) (hp c)).finite_area
  have hZ (c : Fin (T.cut o).components) : μ c (Z c) ≠ ⊤ :=
    ne_top_of_le_ne_top (hμ c) (measure_mono (subset_univ _))
  have hsum := Finset.sum_le_sum (s := U) (fun c _ =>
    actual_piece_trimmed_mass_real_lower l.group F hs hd (p c) (hp c) hf b hb hlength hsmall)
  change (∑ c ∈ U, (1 - 3 * b / Real.pi) * (μ c univ).toReal) ≤
    ∑ c ∈ U, (μ c (Z c)).toReal at hsum
  rw [← Finset.mul_sum, ← ENNReal.toReal_sum (fun c _ => hμ c),
    ← ENNReal.toReal_sum (fun c _ => hZ c)] at hsum
  have hfull : (∑ c ∈ U, μ c univ) =
      ENNReal.ofReal (2 * Real.pi * ((((T.cut o).cuspSet U).card : ℝ) - 1)) :=
    (SourceBranchArea.original_native_planar_branch_area A T AC Cuts o X κ ho l
      p hp hY e U hside hgen).1
  have hcard : (2 : ℝ) ≤ (((T.cut o).cuspSet U).card : ℝ) := by
    have h := LogCuspBudget.planar_side_vertex_budget (T.cut o) (T.cut_stable o) e U hside hgen
    have hpos := Finset.card_pos.mpr hside.1
    exact_mod_cast (show 2 ≤ ((T.cut o).cuspSet U).card by omega)
  rw [hfull, ENNReal.toReal_ofReal (by nlinarith [Real.pi_pos])] at hsum
  exact hsum

theorem physical_conductance_ratio_le (x y δ b : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hxδ : x ≤ δ) (hyδ : y ≤ δ) (hδ : δ ≤ b / 4) :
    conductance x (physicalTrimmingRadius x b) /
        conductance y (physicalTrimmingRadius y b) ≤ 2 * (x / y) := by
  have hb : 0 < b := by linarith
  obtain ⟨hX₀, hX⟩ := actual_trimming_conductance_error x δ b hx hxδ hδ
  have hY := (actual_trimming_conductance_error y δ b hy hyδ hδ).1
  have hY₀ : 0 < y / Real.pi := div_pos hy Real.pi_pos
  have hB : 1 + 4 * δ / b ≤ 2 := by
    have hb' : 4 * δ / b ≤ 1 := (div_le_one hb).mpr (by linarith)
    linarith
  calc
    _ ≤ conductance x (physicalTrimmingRadius x b) / (y / Real.pi) :=
      div_le_div_of_nonneg_left ((div_pos hx Real.pi_pos).le.trans hX₀) hY₀ hY
    _ ≤ (x / Real.pi * 2) / (y / Real.pi) :=
      div_le_div_of_nonneg_right (hX.trans (mul_le_mul_of_nonneg_left hB (by positivity))) hY₀.le
    _ = _ := by
      field_simp [Real.pi_ne_zero, hy.ne']

set_option maxHeartbeats 2400000 in
-- The weighted sum uses the same cut realization, retention mask, and orbit identity.
/-- The actual leaf part of the attachment trace is controlled, pointwise
on the original complete WP surface, by the measured nested leaf statistic. -/
theorem actual_retained_leaf_trace_le_statistic (C : CollarGeometry G H T)
    (hg : 17 ≤ g) (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin k → Finset (Fin (T.cut o).components)) (b τ δ : ℝ) (hb : 0 ≤ b)
    (hδ : δ ≤ b / 4) (hcollar : δ < 2 * Real.arsinh 1)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hlen : ∀ e, H.length (κ e) ≤ δ)
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (κ e) = some ((T.cut o).cuspSet (U e))) :
    let K := actualTrimmedAmbient l.group F b
    let E := retainedSourceEdges A T AC o X κ l p U K b τ
    let W := fun e => nativeSideMass A T AC o X κ l p (U e) K
    let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
    let pairs := (E ×ˢ (Finset.univ \ E)).filter (fun q => U q.2 ⊂ U q.1)
    (∑ q ∈ pairs, ENNReal.ofReal ((c q.1 / c q.2) * (W q.2 / W q.1) ^ 2)) ≤
      8 * allHighRetainedLeafStatistic T τ δ X := by
  classical
  dsimp only
  let K := actualTrimmedAmbient l.group F b
  let E := retainedSourceEdges A T AC o X κ l p U K b τ
  let W := fun e => nativeSideMass A T AC o X κ l p (U e) K
  let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
  let pairs := (E ×ˢ (Finset.univ \ E)).filter (fun q => U q.2 ⊂ U q.1)
  let d (e : Fin k) : ℝ := (((T.cut o).cuspSet (U e)).card : ℝ) - 1
  let γ (q : Fin k × Fin k) := (κ q.1, κ q.2)
  let S (γ : H.Primitive g n X) := (H.planarSide γ).getD ∅
  have hS (e : Fin k) : S (κ e) = (T.cut o).cuspSet (U e) := by simp [S, hlabel e]
  have hInj : Function.Injective γ := by
    intro e f hef
    have hκ := T.orbit_injective o X κ ho
    exact Prod.ext (hκ (congrArg Prod.fst hef)) (hκ (congrArg Prod.snd hef))
  have hStat := high_retained_leaf_weight_sum_le_statistic T C hg X τ δ hcollar
    (pairs.image γ) (fun q => S q.1) (fun q => S q.2) (by
      intro q hq
      obtain ⟨ef, hef, rfl⟩ := Finset.mem_image.mp hq
      have hProduct := Finset.mem_filter.mp hef
      have hRet := (Finset.mem_product.mp hProduct.1).1
      have hEligible := (retained_source_edge_eligible A T AC Cuts o X κ ho l
        p hp hY U K b τ δ hδ ef.1 hRet (hlen ef.1) (hside ef.1) (hgen ef.1)
        _ (hlabel ef.1) rfl).2
      rw [planarPrimitiveCuspType_of_side H (κ ef.1) _ (hlabel ef.1)] at hEligible
      simp only [γ, hS]
      exact ⟨hlabel ef.1, hlabel ef.2,
        strict_cusp_subset_of_planar_side_subset (T.cut o) (T.cut_stable o)
          ef.2 ef.1 (U ef.2) (U ef.1) (hside ef.2) (hgen ef.2)
          (hside ef.1) (hgen ef.1) hProduct.2,
        hlen ef.1, hlen ef.2, hEligible⟩)
  rw [Finset.sum_image (fun _ _ _ _ h => hInj h)] at hStat
  simp only [γ, hS] at hStat
  have hquarter : b ≤ 1 / 4 := by
    have hExp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : (2 * Real.exp 1)⁻¹ ≤ (4 : ℝ)⁻¹ :=
      (inv_le_inv₀ (by positivity : 0 < 2 * Real.exp 1) (by norm_num : (0 : ℝ) < 4)).mpr
        (by linarith)
    exact hsmall.trans (by simpa only [one_div] using hinv)
  have hfactor : 1 / 2 ≤ 1 - 3 * b / Real.pi := by
    have h : 3 * b / Real.pi ≤ 1 / 2 :=
      (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    linarith
  have hd (e : Fin k) : 0 < d e := by
    have hCard : (2 : ℝ) ≤ (((T.cut o).cuspSet (U e)).card : ℝ) := by
      exact_mod_cast H.planar_stable (κ e) _ (hlabel e)
    dsimp [d]
    linarith
  have hLower (e : Fin k) : Real.pi * d e ≤ W e := by
    have hlo := native_trimmed_planar_cap_mass_lower T A AC Cuts o X κ ho l p hp hY
      e (U e) (hside e) (hgen e) b δ hb hδ hsmall hlen
    calc
      _ = (1 / 2) * (2 * Real.pi * d e) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hfactor (mul_nonneg (by positivity) (hd e).le)).trans hlo
  have hUpper (e : Fin k) : W e ≤ 2 * Real.pi * d e :=
    nativeSideMass_le A T AC Cuts o X κ ho l p hp hY e (U e) (hside e) (hgen e) K
  have hW_nonneg (e : Fin k) : 0 ≤ W e := nativeSideMass_nonneg A T AC o X κ l p (U e) K
  have hMassRatio (e f : Fin k) : W f / W e ≤ 2 * (d f / d e) := by
    have hpos : 0 < Real.pi * d e := mul_pos Real.pi_pos (hd e)
    calc
      _ ≤ W f / (Real.pi * d e) := div_le_div_of_nonneg_left (hW_nonneg f) hpos (hLower e)
      _ ≤ (2 * Real.pi * d f) / (Real.pi * d e) :=
        div_le_div_of_nonneg_right (hUpper f) hpos.le
      _ = _ := by field_simp [Real.pi_ne_zero, (hd e).ne']
  change (∑ q ∈ pairs, ENNReal.ofReal ((c q.1 / c q.2) * (W q.2 / W q.1) ^ 2)) ≤ _
  calc
    _ ≤ ∑ q ∈ pairs, 8 * ENNReal.ofReal
        ((d q.2 / d q.1) ^ 2 * (H.length (κ q.1) / H.length (κ q.2))) := by
      apply Finset.sum_le_sum
      intro q _
      rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hCond := physical_conductance_ratio_le _ _ δ b
        (H.length_pos _) (H.length_pos _) (hlen q.1) (hlen q.2) hδ
      have hm := pow_le_pow_left₀ (div_nonneg (hW_nonneg q.2) (hW_nonneg q.1))
        (hMassRatio q.1 q.2) 2
      calc
        _ ≤ 2 * (H.length (κ q.1) / H.length (κ q.2)) * (2 * (d q.2 / d q.1)) ^ 2 :=
          mul_le_mul hCond hm (sq_nonneg _)
            (mul_nonneg (by norm_num)
              (div_nonneg (H.length_pos (κ q.1)).le (H.length_pos (κ q.2)).le))
        _ = _ := by ring
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul' le_rfl hStat

end WP.V5.Stage1.PruningAttachment
