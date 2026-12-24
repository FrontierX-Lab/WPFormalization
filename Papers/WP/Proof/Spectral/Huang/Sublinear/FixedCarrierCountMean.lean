import Papers.WP.Proof.Spectral.Huang.Sublinear.FixedCarrierCountReindex
import Papers.WP.Proof.Spectral.Huang.Sublinear.FixedCarrierCountAllocation
import Papers.WP.Proof.Spectral.Huang.Sublinear.FixedCarrierScale
import Papers.WP.Proof.Local.RootedOrbitLinear.Length
import Papers.WP.Proof.Local.PhysicalCarrierCounting.Catalogue

/-! The original fixed-type marked-cut count on the WP probability space. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.CarrierCount

open Set MeasureTheory WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.GenuineChildCut
open WP.V5.SourceCuspLabels
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Spectral WP.V5.SourceLabels WP.V5.SourceSlotRealization WP.V5.GlobalEdges
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

universe u v w z

private theorem fixed_type_cusp_sum_le {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r : ℕ} (h a k : ℕ) (hLarge : h + k < g) (hs : WP.Stable h (a + k))
    (W : ℝ) (hW : 0 ≤ W)
    (hb : ∀ p : CarrierPattern k, (∑ q : ComplementaryAllocation p g n h a,
      q.labeledWeight G) ≤ W) :
    (∑ o : T.Orbit g n r, (T.coefficient o).toReal *
      ((fixedTypeRoots (T.cut o) h a k).card : ℝ) *
        ((T.cut o).volumeProduct G (fun _ => 0) / cuspVolume G g n)) ≤
      (r.factorial : ℝ) * Fintype.card (CarrierPattern k) * W := by
  have hCoef : (k.factorial : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [fixed_type_zero_volume_class_sum T h a k hLarge, mul_div_assoc, Finset.sum_div]
  simp_rw [Finset.sum_div, mul_div_assoc]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * ((r.factorial : ℝ) * Fintype.card (CarrierPattern k) * W) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ _p : SlotPattern k, (r.factorial : ℝ) * W := by
          apply Finset.sum_le_sum
          intro p _
          rw [← Finset.mul_sum]
          have hE : (Fintype.card (Fin r ≃ Fin (Fintype.card p.Edge)) : ℝ) ≤ r.factorial := by
            rw [edge_bijections_card]
            split_ifs <;> norm_num
          have hSum := fixed_type_zero_volume_assignments_eq_huang (g := g) (n := n) G p hs
          rw [hSum]
          exact mul_le_mul hE (hb _) (Finset.sum_nonneg fun q _ => q.labeledWeight_nonneg G) (by positivity)
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Fintype.card_congr (slotPatternEquivCarrierPattern k)]
          ring
    _ ≤ _ := by
      have hRW : 0 ≤ (r.factorial : ℝ) * Fintype.card (CarrierPattern k) * W := by positivity
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hCoef hRW

private theorem actual_cut_volume_le_zero {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {n r : ℕ} (D : MulticurveCutData n r) (hr : 1 ≤ r)
    (hConn : D.ConnectedWithin Finset.univ) (st : ∀ v, WP.Stable (D.genus v) (D.boundaryCount v))
    (L : ℝ) (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ L) :
    D.volumeProduct G x ≤ Real.exp ((r : ℝ) * L) * D.volumeProduct G (fun _ => 0) := by
  have hv (v : Fin D.components) : D.boundaryLengths (fun _ => 0) v = fun _ => 0 := by
    funext j
    unfold MulticurveCutData.boundaryLengths
    split <;> rfl
  have hsum : (∑ e, x e) ≤ (r : ℝ) * L := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => (hx e).2 :
        (∑ e : Fin r, x e) ≤ ∑ _e : Fin r, L)
  unfold MulticurveCutData.volumeProduct
  calc
    _ ≤ ∏ v, cuspVolume G (D.genus v) (D.boundaryCount v) *
        Real.exp ((∑ j, D.boundaryLengths x v j) / 2) := by
      apply Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
      intro v _
      exact actual_stable_boundary_upper G _ _ (st v) (CutGraphData.boundaryCount_pos D hr hConn v)
        _ (D.boundaryLengths_nonneg x (fun e => (hx e).1) v)
    _ = (∏ v, cuspVolume G (D.genus v) (D.boundaryCount v)) * Real.exp (∑ e, x e) := by
      rw [Finset.prod_mul_distrib, multicurve_boundary_exp_product]
    _ ≤ _ := by
      simp only [hv]
      exact ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum)
        (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg))).trans_eq (mul_comm _ _)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {g n r : ℕ}
  (beta : ∀ X : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

/-- The finite isomorphism-class catalogue counts actual marked cut windows
and all roots of the prescribed fixed type exactly once. -/
theorem actual_fixed_type_window_count_catalogue_at_original_lift (L : ℝ) (h a k : ℕ)
    (X : G.Moduli g n (fun _ => 0)) :
    (∑' sigma : Window (A.model g n X) r L,
      ((fixedTypeRoots (descriptor (A.model g n X) (hcA g n X)
        (chosenSourceLift (A.model g n X).surface) (beta X) sigma) h a k).card : ℝ≥0∞)) =
      ∑ o : T.Orbit g n r, actualOrderedFixedTypeCount A hcA (T.cut o) L beta h a k X := by
  simpa only [actualOrderedFixedTypeCount] using
    WP.V5.OuterSigned.actual_window_catalogue_partition A T hcA X (beta X)
      (fun sigma : Window (A.model g n X) r L =>
        ((fixedTypeRoots (descriptor (A.model g n X) (hcA g n X)
          (chosenSourceLift (A.model g n X).surface) (beta X) sigma) h a k).card : ℝ≥0∞))

/-- The same windows and roots are counted for every labelling of the
original coherent lift, whose existence is supplied by the proof. -/
theorem actual_fixed_type_window_count_catalogue (L : ℝ) (h a k : ℕ)
    (X : G.Moduli g n (fun _ => 0)) :
    ∃ hLift : ∀ Y : G.Moduli g n (fun _ => 0),
        ∃ σ : sourceDeck (A.model g n Y).surface →* SL(2, ℝ),
          ∀ a : sourceDeck (A.model g n Y).surface,
            (QuotientGroup.mk (σ a) : PSL2) = (a : PSL2),
      let lift Y := liftFromExistence _ (hLift Y)
      ∀ labels : ∀ Y, Fin n ≃ ParabolicCuspClass (lift Y).group,
        (∑' sigma : Window (A.model g n X) r L,
          ((fixedTypeRoots (descriptor (A.model g n X) (hcA g n X)
            (lift X) (labels X) sigma) h a k).card : ℝ≥0∞)) =
          ∑ o : T.Orbit g n r,
            actualOrderedFixedTypeCountAtLift A hcA (T.cut o) L h a k X (lift X) (labels X) := by
  refine ⟨fun Y => exists_real_lifting_hom_of_lift (chosenSourceLift (A.model g n Y).surface), ?_⟩
  dsimp only
  intro labels
  exact actual_fixed_type_window_count_catalogue_at_original_lift A T hcA labels L h a k X

include S0 in
/-- Genuine WP-probability expectation bound for fixed-type geometric star
roots with exactly r positive physical edges in the bounded window. -/
theorem actual_fixed_type_ordered_probability_mean_le
    (hg : WP.Stable g n) (hn : 1 ≤ n) (hLabels : SourceLabelsAgree A hcA beta W0 hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (hr : 1 ≤ r)
    (h a k : ℕ) (hLarge : h + k < g) (hs : WP.Stable h (a + k))
    (L W : ℝ) (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hb : ∀ p : CarrierPattern k, (∑ q : ComplementaryAllocation p g n h a,
      q.labeledWeight G) ≤ W) :
    (∫⁻ X, (∑ o : T.Orbit g n r, actualOrderedFixedTypeCount A hcA (T.cut o) L beta h a k X)
      ∂wpProbability G g n) ≤
      ENNReal.ofReal (Real.exp ((r : ℝ) * L) * ((r.factorial : ℝ) *
        Fintype.card (CarrierPattern k) * W) * (L ^ 2 / 2) ^ r) := by
  let V := cuspVolume G g n
  let C : ℝ := Real.exp ((r : ℝ) * L) * ((r.factorial : ℝ) * Fintype.card (CarrierPattern k) * W)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hV : 0 < V := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hg hn
  have hmass : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal (G.finite_volume g n _ hg (fun _ => le_rfl))).symm
  have each (o : T.Orbit g n r) := actual_ordered_fixed_type_count_wp_integral_at_original_lift A hcA
    (T.cut o) L beta W0 S0 (T.cut_stable o) h a k hg hLabels h11 h20 (T.cut_connected o) (T.cut_euler o)
  let f (o : T.Orbit g n r) (x : PositiveLengths r) : ℝ :=
    (T.coefficient o).toReal * ((fixedTypeRoots (T.cut o) h a k).card : ℝ) *
      ((T.cut o).volumeProduct G x.val / V)
  have hv (o : T.Orbit g n r) (x : Fin r → ℝ) : 0 ≤ (T.cut o).volumeProduct G x :=
    Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hf (o : T.Orbit g n r) (x : PositiveLengths r) : 0 ≤ f o x := by
    dsimp [f]
    positivity [hv o x.val]
  let mu := positiveLengthMeasure.restrict {x : PositiveLengths r | ∀ e, x.val e ≤ L}
  let A₀ (o : T.Orbit g n r) (x : PositiveLengths r) :=
    ENNReal.ofReal (f o x) * ∏ e, ENNReal.ofReal (x.val e)
  have hnorm (o : T.Orbit g n r) :
      (ENNReal.ofReal V)⁻¹ *
        (∫⁻ X, actualOrderedFixedTypeCount A hcA (T.cut o) L beta h a k X ∂G.wpMeasure g n (fun _ => 0)) =
        ∫⁻ x, A₀ o x ∂mu := by
    rw [(each o).2, ← mul_assoc, ← lintegral_const_mul']
    · apply lintegral_congr
      intro x
      have hc : (T.coefficient o) ≠ ∞ := by
        apply ENNReal.inv_ne_top.mpr
        exact_mod_cast (T.cut o).orientationStabilizerIndex_pos.ne'
      dsimp only [A₀, f]
      rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)),
        ENNReal.ofReal_mul (ENNReal.toReal_nonneg (a := T.coefficient o)), ENNReal.ofReal_toReal hc,
        ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos hV]
      simp only [div_eq_mul_inv]
      change (ENNReal.ofReal V)⁻¹ * T.coefficient o *
        (((fixedTypeRoots (T.cut o) h a k).card : ℝ≥0∞) *
          ENNReal.ofReal ((T.cut o).volumeProduct G x.val) * ∏ e, ENNReal.ofReal (x.val e)) =
        T.coefficient o * ((fixedTypeRoots (T.cut o) h a k).card : ℝ≥0∞) *
          (ENNReal.ofReal ((T.cut o).volumeProduct G x.val) * (ENNReal.ofReal V)⁻¹) *
            ∏ e, ENNReal.ofReal (x.val e)
      ring
    · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hV))
        (ENNReal.inv_ne_top.mpr (by exact_mod_cast (T.cut o).orientationStabilizerIndex_pos.ne'))
  have hsum (s : Finset (T.Orbit g n r)) :
      (∑ o ∈ s, ∫⁻ x, A₀ o x ∂mu) ≤ ∫⁻ x, ∑ o ∈ s, A₀ o x ∂mu := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert o s ho ih =>
      simp only [Finset.sum_insert ho]
      exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
  have hset : MeasurableSet {x : PositiveLengths r | ∀ e, x.val e ≤ L} := by
    have hx (e : Fin r) : Measurable (fun x : PositiveLengths r => x.val e) :=
      (measurable_pi_apply e).comp measurable_subtype_coe
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter
      (fun e : Fin r => measurableSet_le (hx e) measurable_const)
  have hpoint (x : PositiveLengths r) (hx : ∀ e, x.val e ≤ L) :
      (∑ o : T.Orbit g n r, f o x) ≤ C := by
    dsimp only [C]
    calc
      _ ≤ Real.exp ((r : ℝ) * L) * (∑ o : T.Orbit g n r, (T.coefficient o).toReal *
          ((fixedTypeRoots (T.cut o) h a k).card : ℝ) *
            ((T.cut o).volumeProduct G (fun _ => 0) / V)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro o _
        unfold f
        calc
          _ ≤ (T.coefficient o).toReal * ((fixedTypeRoots (T.cut o) h a k).card : ℝ) *
              ((Real.exp ((r : ℝ) * L) * (T.cut o).volumeProduct G (fun _ => 0)) / V) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (actual_cut_volume_le_zero G (T.cut o) hr (T.cut_connected o) (T.cut_stable o) L x.val
                (fun e => ⟨(x.property e).le, hx e⟩)) hV.le)
              (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (fixed_type_cusp_sum_le T h a k hLarge hs W hW hb) (Real.exp_pos _).le
  rw [wpProbability, lintegral_smul_measure, smul_eq_mul, hmass,
    lintegral_finsetSum _ (fun o _ => (each o).1), Finset.mul_sum]
  simp_rw [hnorm]
  refine (hsum Finset.univ).trans ?_
  calc
    _ ≤ ∫⁻ x : PositiveLengths r in {x | ∀ e, x.val e ≤ L},
        ENNReal.ofReal C * ∏ e, ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
      apply setLIntegral_mono' hset
      intro x hx
      unfold A₀
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun o _ => hf o x)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hpoint x hx)) le_rfl
    _ = ENNReal.ofReal C *
        (∫⁻ x : PositiveLengths r in {x | ∀ e, x.val e ≤ L},
          ∏ e, ENNReal.ofReal (x.val e) ∂positiveLengthMeasure) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * (L ^ 2 / 2) ^ r) := by
      rw [ENNReal.ofReal_mul hC]
      exact mul_le_mul' le_rfl (WP.V5.Stage1.RootedOrbitLinear.actual_positive_twist_integral_le r L hL)

include S0 in
/-- The unweighted, genuine ordered marked-cut count of fixed type has the
quantitative (S.12) rate. The bounded physical perimeter can only reduce
this count, since the count here uses the enclosing edge-length box. -/
theorem sublinear_fixed_type_ordered_expected_count_bound_at_original_lift
    (h a k : ℕ) (hs : WP.Stable h (a + k)) (hm : 1 ≤ carrierComplexity h a k)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ (C : ℝ) (n₀ Ac : ℕ), 4 ≤ C ∧ 2 ≤ n₀ ∧ 1 ≤ Ac ∧
      ∀ (g n r : ℕ) (hg : WP.Stable g n)
        (beta : ∀ X : G.Moduli g n (fun _ => 0),
          Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group),
        SourceLabelsAgree A hcA beta W0 hg → 1 ≤ r → n₀ ≤ n →
        let m := carrierComplexity h a k
        let Cm := ((Ac * (m + m) : ℕ) : ℝ) ^ (Ac * (m + m))
        C * ((n + (m + m) ^ 2 : ℕ) : ℝ) ≤ g →
        (∫⁻ X, (∑ o : T.Orbit g n r,
          actualOrderedFixedTypeCount A hcA (T.cut o) L beta h a k X) ∂wpProbability G g n) ≤
          ENNReal.ofReal
            (Real.exp ((r : ℝ) * L) * ((r.factorial : ℝ) * Fintype.card (CarrierPattern k) * Cm) *
              (L ^ 2 / 2) ^ r * (((n : ℝ) ^ 2 / g) * ((n : ℝ) / g) ^ (m - 1))) := by
  obtain ⟨C, n₀, Ac, hC, hn₀, hA, hWeight⟩ := sublinear_pattern_weight_unfiltered
  refine ⟨C, n₀, Ac, hC, hn₀, hA, ?_⟩
  intro g n r hg beta hLabels hr hn
  dsimp only
  intro hgBudget
  let m := carrierComplexity h a k
  let Cm := ((Ac * (m + m) : ℕ) : ℝ) ^ (Ac * (m + m))
  let W := Cm * (((n : ℝ) ^ 2 / g) * ((n : ℝ) / g) ^ (m - 1))
  have hW : 0 ≤ W := by dsimp [W, Cm]; positivity
  have hd : 4 * (n + (m + m) ^ 2) ≤ g := by
    exact_mod_cast ((mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)).trans hgBudget)
  have hmk : h + k ≤ m + 2 := by unfold m carrierComplexity; omega
  have ht : 2 ≤ m + m := by omega
  have ht2 : 2 * (m + m) ≤ (m + m) ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_right (m + m) ht
  have hlg : h + k < g := by omega
  have h11 : (g,n) ≠ (1,1) := by intro he; have := congrArg Prod.fst he; omega
  have h20 : (g,n) ≠ (2,0) := by intro he; have := congrArg Prod.fst he; omega
  refine (actual_fixed_type_ordered_probability_mean_le A T hcA W0 S0 beta hg
    (by omega) hLabels h11 h20 hr h a k hlg hs L W hL hW
    (fun p => hWeight P G g n h a k p hm hn hgBudget)).trans_eq ?_
  congr 1
  simp only [W, Cm, m]
  ring

include S0 in
/-- The same fixed-window expectation estimate, with the actual coherent
lift read from the original WP source. -/
theorem sublinear_fixed_type_ordered_expected_count_bound
    (h a k : ℕ) (hs : WP.Stable h (a + k)) (hm : 1 ≤ carrierComplexity h a k)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ (C : ℝ) (n₀ Ac : ℕ), 4 ≤ C ∧ 2 ≤ n₀ ∧ 1 ≤ Ac ∧
      ∀ (g n r : ℕ) (hg : WP.Stable g n)
        (labels : ∀ X : G.Moduli g n (fun _ => 0),
          Fin n ≃ ParabolicCuspClass (chosenWPLift W0 g n hg X).group),
        SourceLabelsAgreeAtLift A hcA W0 (chosenWPLift W0 g n hg) labels hg → 1 ≤ r → n₀ ≤ n →
        let m := carrierComplexity h a k
        let Cm := ((Ac * (m + m) : ℕ) : ℝ) ^ (Ac * (m + m))
        C * ((n + (m + m) ^ 2 : ℕ) : ℝ) ≤ g →
        (∫⁻ X, (∑ o : T.Orbit g n r,
          actualOrderedFixedTypeCountAtLift A hcA (T.cut o) L h a k X
            (chosenWPLift W0 g n hg X) (labels X)) ∂wpProbability G g n) ≤
          ENNReal.ofReal
            (Real.exp ((r : ℝ) * L) * ((r.factorial : ℝ) * Fintype.card (CarrierPattern k) * Cm) *
              (L ^ 2 / 2) ^ r * (((n : ℝ) ^ 2 / g) * ((n : ℝ) / g) ^ (m - 1))) :=
  sublinear_fixed_type_ordered_expected_count_bound_at_original_lift A T hcA W0 S0 h a k hs hm L hL

end WP.V5.Stage1.CarrierCount
