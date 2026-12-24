import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningWPWindowConvergence

/-! The original short cap scores, the native retained star and its
inclusive positive spectral counts in Appendix Q.5. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology BigOperators

namespace WP.V5.Stage1.PruningCapScoreComparison

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.RandomGeometry WP.V5.DenseGeometry WP.V5.EndpointCuts WP.V5.EndpointWaists
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.PruningAttachment WP.V5.Stage1.PruningRetainedArea
open WP.V5.Spectral.SupercriticalStar WP.V5.Task2.CriticalMoving

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}

/-- The inclusive score count of physical planar waists in the original
length cutoff. The primitive geodesic, rather than its cusp type, is counted. -/
def shortCapScoreCount {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (δ t : ℝ) : ℕ := by
  classical
  exact ((pruningWaists (H := H) X δ).filter fun c =>
    capScore P g n (planarPrimitiveCuspType H c) (H.length c) ≤ t).card

variable (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (ho : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance scoreDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance scoreFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ ho)
local notation "S" => denseS P g n
local notation "score" => fun e : Fin k =>
  capScore P g n (planarPrimitiveCuspType H (κ e)) (H.length (κ e))

/-- The exact multiplicative factors relating a physical cap score to
the native trimmed branch rate. This applies to every edge of the original cut. -/
theorem native_pruning_cap_rate_bounds
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (R i).point '' intrinsicInterior (R i).model)
    (U : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (κ e) = some ((T.cut o).cuspSet (U e)))
    (b δ : ℝ) (hb : 0 ≤ b) (hbπ : b < Real.pi / 3) (hδ : δ ≤ b / 4)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hlen : ∀ e, H.length (κ e) ≤ δ) (hS : 0 < S)
    (e : Fin k) :
    let W := nativeSideMass A T AC o X κ l p (U e) (actualTrimmedAmbient l.group F b)
    let c := conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
    let K := (1 + 4 * δ / b) / (1 - 3 * b / Real.pi)
    0 < W ∧ score e ≤ (physicalP * S) * (c / W) ∧
      (physicalP * S) * (c / W) ≤ K * score e := by
  dsimp only
  let W := nativeSideMass A T AC o X κ l p (U e) (actualTrimmedAmbient l.group F b)
  let ell := H.length (κ e)
  let c := conductance ell (physicalTrimmingRadius ell b)
  let k' := ((T.cut o).cuspSet (U e)).card
  let a := 2 * Real.pi * ((k' : ℝ) - 1)
  let d := 1 - 3 * b / Real.pi
  have hk' : (2 : ℝ) ≤ k' := by
    exact_mod_cast H.planar_stable (κ e) _ (hlabel e)
  have ha : 0 < a := mul_pos (by positivity) (by linarith)
  have hd : 0 < d := by
    apply sub_pos.mpr
    exact (div_lt_one Real.pi_pos).mpr (by linarith)
  have hWmin : d * a ≤ W :=
    native_trimmed_planar_cap_mass_lower T A AC Cuts o X κ ho l p hp hY e (U e)
      (hside e) (hgen e) b δ hb hδ hsmall hlen
  have hW : 0 < W := (mul_pos hd ha).trans_le hWmin
  have hWmax : W ≤ a :=
    nativeSideMass_le A T AC Cuts o X κ ho l p hp hY e (U e) (hside e) (hgen e) _
  have hel : 0 < ell := H.length_pos _
  obtain ⟨hclow, hcmax⟩ := actual_trimming_conductance_error ell δ b hel (hlen e) hδ
  have hP : 0 < physicalP * S := mul_pos (by unfold physicalP; positivity) hS
  have hnorm : physicalP * S * ((ell / Real.pi) / a) = score e := by
    dsimp only
    unfold capScore
    rw [planarPrimitiveCuspType_of_side H (κ e) _ (hlabel e)]
    unfold physicalP
    change 2 * Real.pi ^ 2 * S * ((ell / Real.pi) / a) = S * ell / ((k' : ℝ) - 1)
    dsimp only [a]
    have hkn : (k' : ℝ) - 1 ≠ 0 := by linarith
    field_simp [Real.pi_ne_zero, hkn]
  dsimp only at hnorm
  refine ⟨hW, ?_, ?_⟩
  · rw [← hnorm]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left (div_nonneg hel.le Real.pi_pos.le) hW hWmax).trans
        (div_le_div_of_nonneg_right hclow hW.le)) hP.le
  · calc
      physicalP * S * (c / W) ≤ physicalP * S * ((ell / Real.pi * (1 + 4 * δ / b)) / (d * a)) :=
        mul_le_mul_of_nonneg_left
          ((div_le_div_of_nonneg_left ((div_pos hel Real.pi_pos).le.trans hclow)
            (mul_pos hd ha) hWmin).trans
            (div_le_div_of_nonneg_right hcmax (mul_pos hd ha).le)) hP.le
      _ = (1 + 4 * δ / b) / (1 - 3 * b / Real.pi) * score e := by
        dsimp only
        rw [← hnorm]
        change _ = _ / d * _
        field_simp [hd.ne', ha.ne', Real.pi_ne_zero]

/-- The original short cap scores give a lower count in the same retained
star by the physical conformal collar bounds and the retained mass fraction. -/
theorem original_short_cap_score_count_le_retained_star
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (R i).point '' intrinsicInterior (R i).model)
    (U : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (κ e) = some ((T.cut o).cuspSet (U e)))
    (b δ τ Λ : ℝ) (hb : 0 ≤ b) (hδ₀ : 0 ≤ δ) (hbπ : b < Real.pi / 3) (hδ : δ ≤ b / 4)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hcut : ∀ c, c ∈ pruningWaists (H := H) X δ ↔ c ∈ range κ)
    (hlen : ∀ e, H.length (κ e) ≤ δ) (hS : 0 < S)
    (hg : 2 ≤ g) (hΛ : 0 ≤ Λ) (hΛτ : Λ ≤ τ)
    (hfrac : selectedNativeCapFraction A T AC o X κ l p U b τ < 1) :
    let α := (1 + 4 * δ / b) / (1 - 3 * b / Real.pi)
    let μ := selectedNativeCapFraction A T AC o X κ l p U b τ
    let t := physicalP * S * Λ
    let m := nativeRetainedLeafMass A T AC o X κ l p U b τ
    let c := nativeRetainedConductance A T AC o X κ l p U b τ
    let m₀ := nativeRetainedRootMass A T AC o X κ l p U b τ
    shortCapScoreCount (H := H) X δ ((1 - μ) * t / α) ≤ starPositiveCount m₀ m c Λ := by
  classical
  dsimp only
  let E := retainedSourceEdges A T AC o X κ l p U (actualTrimmedAmbient l.group F b) b τ
  let m := nativeRetainedLeafMass A T AC o X κ l p U b τ
  let c := nativeRetainedConductance A T AC o X κ l p U b τ
  let μ := selectedNativeCapFraction A T AC o X κ l p U b τ
  let α := (1 + 4 * δ / b) / (1 - 3 * b / Real.pi)
  let t := physicalP * S * Λ
  have hP : 0 < physicalP * S := mul_pos (by unfold physicalP; positivity) hS
  have hμ : 0 ≤ μ := div_nonneg
    (Finset.sum_nonneg (fun e _ => nativeSideMass_nonneg A T AC o X κ l p (U e) _))
    ENNReal.toReal_nonneg
  have hα : 0 < α := by
    apply div_pos
    · linarith [div_nonneg (show 0 ≤ 4 * δ by positivity) hb]
    · exact sub_pos.mpr ((div_lt_one Real.pi_pos).mpr (by linarith))
  have hcount (x : ℝ) : shortCapScoreCount (H := H) X δ x =
      ((Finset.univ : Finset (Fin k)).filter (fun e => score e ≤ x)).card := by
    have heq : pruningWaists (H := H) X δ = Finset.univ.image κ := by
      ext q
      simp only [hcut, Finset.mem_image, Finset.mem_univ, true_and, mem_range]
    unfold shortCapScoreCount
    rw [heq, Finset.filter_image, Finset.card_image_of_injective _ (T.orbit_injective o X κ ho)]
  obtain ⟨_, _, _, _, _, hstar⟩ := actual_native_retained_star_count A T AC o X κ l ho hg
    p U b τ δ hb hsmall hbπ.le hδ hlen hfrac
  have hd (e : Fin k) := native_pruning_cap_rate_bounds A T AC Cuts o X κ ho l
    p hp hY U hside hgen hlabel b δ hb hbπ hδ hsmall hlen hS e
  have hlow : shortCapScoreCount (H := H) X δ ((1 - μ) * t / α) ≤
      literalRateCount m c ((1 - μ) * Λ) := by
    rw [hcount]
    let K := (Finset.univ : Finset (Fin k)).filter fun e => score e ≤ (1 - μ) * t / α
    let J := (Finset.univ : Finset (Fin E.card)).filter fun j => leafRate m c j ≤ (1 - μ) * Λ
    have hrate (e : K) :
        conductance (H.length (κ e.val)) (physicalTrimmingRadius (H.length (κ e.val)) b) /
          nativeSideMass A T AC o X κ l p (U e.val) (actualTrimmedAmbient l.group F b) ≤
            (1 - μ) * Λ := by
      have he := (Finset.mem_filter.mp e.property).2
      apply (mul_le_mul_iff_right₀ hP).mp
      calc
        _ ≤ α * score e.val := (hd e.val).2.2
        _ ≤ (1 - μ) * t := by
          rw [mul_comm α]
          exact (le_div_iff₀ hα).mp he
        _ = physicalP * S * ((1 - μ) * Λ) := by dsimp only [t]; ring
    have hE (e : K) : e.val ∈ E := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd e.val).1, (hrate e).trans ?_⟩
      calc
        _ ≤ Λ := by nlinarith [mul_nonneg hμ hΛ]
        _ ≤ τ := hΛτ
    let map (e : K) : J :=
      ⟨E.equivFin ⟨e.val, hE e⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        let j := E.equivFin ⟨e.val, hE e⟩
        have hsel : selectedEdge E j = e.val :=
          congrArg Subtype.val (E.equivFin.symm_apply_apply ⟨e.val, hE e⟩)
        change (fun i => conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b) /
          nativeSideMass A T AC o X κ l p (U i) (actualTrimmedAmbient l.group F b))
            (selectedEdge E j) ≤ (1 - μ) * Λ
        rw [hsel]
        exact hrate e⟩⟩
    have hinj : Function.Injective map := by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun e : E => e.val) (E.equivFin.injective (congrArg Subtype.val hxy))
    change K.card ≤ J.card
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective map hinj
  exact hlow.trans (hstar Λ hΛ).1

/-- The two bounds of (Q.14), applied to the very same retained star,
sandwich the original counts between short-cap score counts. The upper
threshold uses the Q.14 energy-to-mass factor and the lower threshold
uses the actual leaf mass fraction and the physical collar distortion. -/
theorem original_count_sandwich_by_short_cap_scores
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (R i).point '' intrinsicInterior (R i).model)
    (U : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (κ e) = some ((T.cut o).cuspSet (U e)))
    (b δ τ Λ r : ℝ) (hb : 0 ≤ b) (hδ₀ : 0 ≤ δ) (hbπ : b < Real.pi / 3) (hδ : δ ≤ b / 4)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hcut : ∀ c, c ∈ pruningWaists (H := H) X δ ↔ c ∈ range κ)
    (hlen : ∀ e, H.length (κ e) ≤ δ) (hS : 0 < S)
    (hg : 2 ≤ g) (hΛ : 0 ≤ Λ) (hΛτ : Λ ≤ τ) (hr : 0 ≤ r)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (hfrac : selectedNativeCapFraction A T AC o X κ l p U b τ < 1)
    (hcomparison :
      let m := nativeRetainedLeafMass A T AC o X κ l p U b τ
      let c := nativeRetainedConductance A T AC o X κ l p U b τ
      let m₀ := nativeRetainedRootMass A T AC o X κ l p U b τ
      (starPositiveCount m₀ m c Λ : ℝ≥0∞) ≤
        ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ∧
      ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ≤
        (starPositiveCount m₀ m c (r * Λ) : ℝ≥0∞)) :
    let α := (1 + 4 * δ / b) / (1 - 3 * b / Real.pi)
    let μ := selectedNativeCapFraction A T AC o X κ l p U b τ
    let t := physicalP * S * Λ
    (shortCapScoreCount (H := H) X δ ((1 - μ) * t / α) : ℝ≥0∞) ≤
      ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ∧
    ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ≤
      (shortCapScoreCount (H := H) X δ (r * t) : ℝ≥0∞) := by
  classical
  dsimp only at hcomparison ⊢
  let E := retainedSourceEdges A T AC o X κ l p U (actualTrimmedAmbient l.group F b) b τ
  let m := nativeRetainedLeafMass A T AC o X κ l p U b τ
  let c := nativeRetainedConductance A T AC o X κ l p U b τ
  let t := physicalP * S * Λ
  have hP : 0 < physicalP * S := mul_pos (by unfold physicalP; positivity) hS
  have hcount (x : ℝ) : shortCapScoreCount (H := H) X δ x =
      ((Finset.univ : Finset (Fin k)).filter (fun e => score e ≤ x)).card := by
    have heq : pruningWaists (H := H) X δ = Finset.univ.image κ := by
      ext q
      simp only [hcut, Finset.mem_image, Finset.mem_univ, true_and, mem_range]
    unfold shortCapScoreCount
    rw [heq, Finset.filter_image, Finset.card_image_of_injective _ (T.orbit_injective o X κ ho)]
  obtain ⟨_, _, _, _, _, hstar⟩ := actual_native_retained_star_count A T AC o X κ l ho hg
    p U b τ δ hb hsmall hbπ.le hδ hlen hfrac
  have hd (e : Fin k) := native_pruning_cap_rate_bounds A T AC Cuts o X κ ho l
    p hp hY U hside hgen hlabel b δ hb hbπ hδ hsmall hlen hS e
  have hupp : literalRateCount m c (r * Λ) ≤ shortCapScoreCount (H := H) X δ (r * t) := by
    rw [hcount]
    apply Finset.card_le_card_of_injOn (selectedEdge E)
    · intro j hj
      have hrate := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      calc
        _ ≤ (physicalP * S) * leafRate m c j := (hd (selectedEdge E j)).2.1
        _ ≤ (physicalP * S) * (r * Λ) := mul_le_mul_of_nonneg_left hrate hP.le
        _ = r * t := by dsimp only [t]; ring
    · exact (selectedEdge_injective E).injOn
  constructor
  · apply le_trans _ hcomparison.1
    exact_mod_cast original_short_cap_score_count_le_retained_star A T AC Cuts o X κ ho l
      p hp hY U hside hgen hlabel b δ τ Λ hb hδ₀ hbπ hδ hsmall hcut hlen hS hg hΛ hΛτ hfrac
  · apply hcomparison.2.trans
    exact_mod_cast (hstar (r * Λ) (mul_nonneg hr hΛ)).2.trans hupp

end WP.V5.Stage1.PruningCapScoreComparison
