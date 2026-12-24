import Papers.WP.Proof.Spectral.Huang.Sublinear.FixedCarrierCountMean

/-! Sum over all physical edge counts of one fixed marked carrier type. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.CarrierCount

open Set MeasureTheory Filter WP.External WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.GenuineChildCut
open WP.V5.SourceCuspLabels
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Spectral
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Asymptotics _root_.Topology

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

/-- The edge-unlabelled fixed-type count uses the actual rooted cuts,
divided by the number of ways to label the distinct physical edges. The
box encloses the paper's perimeter window and supplies a count majorant. -/
abbrev actualFixedTypeMarkedCountAtLift {g n : ℕ} (h a k : ℕ) (L : ℝ)
    (X : G.Moduli g n (fun _ => 0)) (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass l.group) : ℝ≥0∞ :=
  ∑ r ∈ Finset.Icc 1 k, ((r.factorial : ℝ≥0∞)⁻¹ *
    ∑ o : T.Orbit g n r, actualOrderedFixedTypeCountAtLift A hcA (T.cut o) L h a k X l labels)

def actualFixedTypeMarkedCount {g n : ℕ}
    (beta : ∀ X : G.Moduli g n (fun _ => 0),
      Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (h a k : ℕ) (L : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ r ∈ Finset.Icc 1 k, ((r.factorial : ℝ≥0∞)⁻¹ *
    ∑ o : T.Orbit g n r, actualOrderedFixedTypeCount A hcA (T.cut o) L beta h a k X)

include S0 in
/-- Quantitative (S.12) expectation on the whole actual fixed-type
marked cut family. The constant is independent of ambient genus/cusps. -/
theorem sublinear_fixed_type_marked_expected_count_bound_at_original_lift {h a k : ℕ}
    (hs : WP.Stable h (a + k)) (hm : 1 ≤ carrierComplexity h a k)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ (C K : ℝ) (n₀ : ℕ), 4 ≤ C ∧ 0 ≤ K ∧ 2 ≤ n₀ ∧
      ∀ (g n : ℕ) (hg : WP.Stable g n)
        (beta : ∀ X : G.Moduli g n (fun _ => 0),
          Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group),
        SourceLabelsAgree A hcA beta W0 hg → n₀ ≤ n →
        let m := carrierComplexity h a k
        C * ((n + (m + m) ^ 2 : ℕ) : ℝ) ≤ g →
        (∫⁻ X, actualFixedTypeMarkedCount A T hcA beta h a k L X ∂wpProbability G g n) ≤
          ENNReal.ofReal (K * (((n : ℝ) ^ 2 / g) * ((n : ℝ) / g) ^ (m - 1))) := by
  obtain ⟨C, n₀, Ac, hC, hn₀, _, hBound⟩ :=
    sublinear_fixed_type_ordered_expected_count_bound_at_original_lift A T hcA W0 S0 h a k hs hm L hL
  let m := carrierComplexity h a k
  let Cm := ((Ac * (m + m) : ℕ) : ℝ) ^ (Ac * (m + m))
  let Kᵣ (r : ℕ) : ℝ := Real.exp ((r : ℝ) * L) * ((r.factorial : ℝ) *
    Fintype.card (CarrierPattern k) * Cm) * (L ^ 2 / 2) ^ r
  let K := ∑ r ∈ Finset.Icc 1 k, Kᵣ r
  have hK (r : ℕ) : 0 ≤ Kᵣ r := by dsimp [Kᵣ, Cm]; positivity
  refine ⟨C, K, n₀, hC, Finset.sum_nonneg fun r _ => hK r, hn₀, ?_⟩
  intro g n hg beta hLabels hn
  dsimp only
  intro hgBudget
  let s := ((n : ℝ) ^ 2 / g) * ((n : ℝ) / g) ^ (m - 1)
  have hs0 : 0 ≤ s := by positivity
  have hd : 4 * (n + (m + m) ^ 2) ≤ g := by
    exact_mod_cast ((mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)).trans hgBudget)
  have h11 : (g,n) ≠ (1,1) := by intro he; have := congrArg Prod.fst he; omega
  have h20 : (g,n) ≠ (2,0) := by intro he; have := congrArg Prod.fst he; omega
  let f (r : ℕ) (X : G.Moduli g n (fun _ => 0)) :=
    ∑ o : T.Orbit g n r, actualOrderedFixedTypeCount A hcA (T.cut o) L beta h a k X
  have hmeas (r : ℕ) : Measurable (f r) := Finset.measurable_sum _ (fun o _ =>
    (actual_ordered_fixed_type_count_wp_integral_at_original_lift A hcA (T.cut o) L beta W0 S0
      (T.cut_stable o) h a k hg hLabels h11 h20 (T.cut_connected o) (T.cut_euler o)).1)
  have hcoeff (r : ℕ) : (r.factorial : ℝ≥0∞)⁻¹ ≤ 1 := by
    apply ENNReal.inv_le_one.mpr
    exact_mod_cast Nat.factorial_pos r
  unfold actualFixedTypeMarkedCount
  change (∫⁻ X, (∑ r ∈ Finset.Icc 1 k, (r.factorial : ℝ≥0∞)⁻¹ * f r X) ∂wpProbability G g n) ≤
    ENNReal.ofReal (K * s)
  rw [lintegral_finsetSum _ (fun r _ => (hmeas r).const_mul _)]
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 k, ENNReal.ofReal (Kᵣ r * s) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [lintegral_const_mul _ (hmeas r)]
      refine (mul_le_mul' (hcoeff r) le_rfl).trans ?_
      rw [one_mul]
      exact hBound g n r hg beta hLabels (Finset.mem_Icc.mp hr).1 hn hgBudget
    _ = ENNReal.ofReal (∑ r ∈ Finset.Icc 1 k, Kᵣ r * s) :=
      (ENNReal.ofReal_sum_of_nonneg fun r _ => mul_nonneg (hK r) hs0).symm
    _ = _ := by rw [← Finset.sum_mul]

include S0 in
/-- The fixed-type marked expectation for the coherent lift and labels of
the original WP source. -/
theorem sublinear_fixed_type_marked_expected_count_bound {h a k : ℕ}
    (hs : WP.Stable h (a + k)) (hm : 1 ≤ carrierComplexity h a k)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ (C K : ℝ) (n₀ : ℕ), 4 ≤ C ∧ 0 ≤ K ∧ 2 ≤ n₀ ∧
      ∀ (g n : ℕ) (hg : WP.Stable g n)
        (labels : ∀ X : G.Moduli g n (fun _ => 0),
          Fin n ≃ ParabolicCuspClass (chosenWPLift W0 g n hg X).group),
        SourceLabelsAgreeAtLift A hcA W0 (chosenWPLift W0 g n hg) labels hg → n₀ ≤ n →
        let m := carrierComplexity h a k
        C * ((n + (m + m) ^ 2 : ℕ) : ℝ) ≤ g →
        (∫⁻ X, actualFixedTypeMarkedCountAtLift A T hcA h a k L X
          (chosenWPLift W0 g n hg X) (labels X) ∂wpProbability G g n) ≤
          ENNReal.ofReal (K * (((n : ℝ) ^ 2 / g) * ((n : ℝ) / g) ^ (m - 1))) :=
  sublinear_fixed_type_marked_expected_count_bound_at_original_lift A T hcA W0 S0 hs hm L hL

include S0 in
/-- The whole fixed-type unweighted marked-carrier expectation is little-o
of the microscopic scale for complexity at least two. -/
theorem sublinear_fixed_type_marked_expected_count_isLittleO
    {ι : Type*} {l : Filter ι} (g n : ι → ℕ)
    (hg : Tendsto g l atTop) (hn : Tendsto n l atTop)
    (hd : Tendsto (fun i => (n i : ℝ) / (g i : ℝ)) l (𝓝 0))
    (hst : ∀ i, WP.Stable (g i) (n i))
    (beta : ∀ i (X : G.Moduli (g i) (n i) (fun _ => 0)),
      Fin (n i) ≃ ParabolicCuspClass (chosenWPLift W0 (g i) (n i) (hst i) X).group)
    (hLabels : ∀ i, SourceLabelsAgreeAtLift A hcA W0
      (chosenWPLift W0 (g i) (n i) (hst i)) (beta i) (hst i))
    {h a k : ℕ} (hs : WP.Stable h (a + k)) (hm : 2 ≤ carrierComplexity h a k)
    (L : ℝ) (hL : 0 ≤ L) :
    (fun i => (∫⁻ X, actualFixedTypeMarkedCountAtLift A T hcA h a k L X
      (chosenWPLift W0 (g i) (n i) (hst i) X) (beta i X)
      ∂wpProbability G (g i) (n i)).toReal) =o[l]
        (fun i => (n i : ℝ) ^ 2 / (g i : ℝ)) := by
  let m := carrierComplexity h a k
  let s (i : ι) := ((n i : ℝ) ^ 2 / g i) * ((n i : ℝ) / g i) ^ (m - 1)
  let mean (i : ι) := ∫⁻ X, actualFixedTypeMarkedCountAtLift A T hcA h a k L X
    (chosenWPLift W0 (g i) (n i) (hst i) X) (beta i X)
    ∂wpProbability G (g i) (n i)
  obtain ⟨C, K, n₀, hC, hK, _, hb⟩ :=
    sublinear_fixed_type_marked_expected_count_bound A T hcA W0 S0 hs (by omega) L hL
  have hbig : (fun i => (mean i).toReal) =O[l] s := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [eventually_fixed_carrier_budget g n hg hd C (by linarith) ((m + m) ^ 2),
      hn.eventually (eventually_ge_atTop n₀)] with i hgi hni
    have hsi : 0 ≤ s i := by positivity
    have hi : mean i ≤ ENNReal.ofReal (K * s i) :=
      hb (g i) (n i) (hst i) (beta i) (hLabels i) hni hgi
    have hFinite : mean i ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hsi,
      ← ENNReal.toReal_ofReal (mul_nonneg hK hsi)]
    exact (ENNReal.toReal_le_toReal hFinite ENNReal.ofReal_ne_top).2 hi
  exact hbig.trans_isLittleO
    (WP.V5.RootFunctional.sublinear_fixed_carrier_scale_isLittleO g n m hm hd)

end WP.V5.Stage1.CarrierCount
