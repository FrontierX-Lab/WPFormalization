import Papers.WP.Proof.Geometry.ActualCuspCutoff.FinitePacking
import Papers.WP.Proof.Geometry.ActualModifiedArea.SourceMean

/-! Appendix N.3, Step 2. Transfer the finite planar resistance failure
count to the uniformly labeled original cusp, using the actual expected
smooth area proved in (N.4). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set MeasureTheory Filter
open scoped Classical BigOperators ENNReal

universe u v w z y

namespace WP.V5.Spectral.PlanarCutoffs
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.ModifiedArea

/-- The original Gurel–Gurevich–Nachmias failure rate. -/
def resistanceFailureRate (u : ℝ) : ℝ := u ^ (-1/3 : ℝ) * Real.log u

/-- Genuine failure of the required effective-resistance and support-size
conditions, on the original finite graph and at the original root. -/
def resistanceFailureVertices {V : Type y} [Fintype V]
    (G : SimpleGraph V) (c u : ℝ) : Finset V :=
  Finset.univ.filter (fun ρ => ¬ ∃ B : Finset V,
    (B.card : ℝ) ≤ c⁻¹ * u ∧ ENNReal.ofReal (c * Real.log u) ≤ effectiveResistance G ρ B)

/-- Average failing fraction for a uniform original cusp label. -/
def meanBadLabelFraction {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (bad : Ω → Fin n → Prop) : ℝ≥0∞ :=
  (n : ℝ≥0∞)⁻¹ * ∫⁻ X, ((Finset.univ.filter (bad X)).card : ℝ≥0∞) ∂μ

theorem mean_bad_labels_eq_mean_event_measures {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (n : ℕ) (bad : Ω → Fin n → Prop)
    (hmeas : ∀ j, MeasurableSet {X | bad X j}) :
    meanBadLabelFraction μ n bad = (n : ℝ≥0∞)⁻¹ * ∑ j : Fin n, μ {X | bad X j} := by
  let indicator (j : Fin n) : Ω → ℝ≥0∞ := Set.indicator {X | bad X j} (fun _ => 1)
  have hi (j : Fin n) : Measurable (indicator j) := measurable_const.indicator (hmeas j)
  have hc (X : Ω) : ((Finset.univ.filter (bad X)).card : ℝ≥0∞) = ∑ j : Fin n, indicator j X := by
    simp only [indicator,Set.indicator_apply,mem_ofPred_eq]
    exact (Finset.sum_boole (bad X) Finset.univ).symm
  unfold meanBadLabelFraction
  simp_rw [hc]
  rw [lintegral_finsetSum _ (fun j _ => hi j)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [indicator]
  rw [lintegral_indicator (hmeas j),lintegral_const,one_mul,Measure.restrict_apply_univ]

/-- The same failure estimate applies to each fixed label once invariance
under exchanging original labels has been established for the intrinsic
failure event. The chosen triangulations need no relabeling symmetry. -/
theorem bad_fixed_label_eq_mean {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (j : Fin n) (bad : Ω → Fin n → Prop)
    (hmeas : ∀ k, MeasurableSet {X | bad X k})
    (hexch : ∀ k, μ {X | bad X k} = μ {X | bad X j}) :
    μ {X | bad X j} = meanBadLabelFraction μ n bad := by
  rw [mean_bad_labels_eq_mean_event_measures μ n bad hmeas]
  simp_rw [hexch]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  have hn : n ≠ 0 := by have hj := j.isLt; omega
  rw [ENNReal.inv_mul_cancel (by exact_mod_cast hn)
    (ENNReal.natCast_ne_top n),one_mul]

/-- Completion measurability of the intrinsic failure events suffices for
the original uniform-label integral. The simultaneous Borel hull changes
no label count almost everywhere and preserves each individual mass. -/
theorem mean_bad_labels_eq_mean_event_measures_of_nullMeasurable {Ω : Type u}
    [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) (bad : Ω → Fin n → Prop)
    (hmeas : ∀ j, NullMeasurableSet {X | bad X j} μ) :
    meanBadLabelFraction μ n bad = (n : ℝ≥0∞)⁻¹ * ∑ j : Fin n, μ {X | bad X j} := by
  let S (j : Fin n) := toMeasurable μ {X | bad X j}
  let hull (X : Ω) (j : Fin n) := X ∈ S j
  have hAll : ∀ᵐ X ∂μ, ∀ j, hull X j ↔ bad X j := by
    apply ae_all_iff.mpr
    intro j
    exact (hmeas j).toMeasurable_ae_eq.mem_iff
  have hCount : meanBadLabelFraction μ n bad = meanBadLabelFraction μ n hull := by
    unfold meanBadLabelFraction
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hAll] with X hX
    have heq : Finset.univ.filter (bad X) = Finset.univ.filter (hull X) := by
      ext j
      simp only [Finset.mem_filter, hX j]
    rw [heq]
  rw [hCount, mean_bad_labels_eq_mean_event_measures μ n hull
    (fun j => measurableSet_toMeasurable μ _)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact measure_toMeasurable _

/-- The Borel old rejection of one fixed label can be chosen after the
completed intrinsic count. Its probability equals the actual mean under
exchange of the original labels, and every intrinsic failure is rejected. -/
theorem bad_fixed_label_borel_hull_eq_mean {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (j : Fin n) (bad : Ω → Fin n → Prop)
    (hmeas : ∀ k, NullMeasurableSet {X | bad X k} μ)
    (hexch : ∀ k, μ {X | bad X k} = μ {X | bad X j}) :
    ∃ E : Set Ω, MeasurableSet E ∧ {X | bad X j} ⊆ E ∧
      μ E = meanBadLabelFraction μ n bad := by
  let E := toMeasurable μ {X | bad X j}
  refine ⟨E,measurableSet_toMeasurable _ _,subset_toMeasurable _ _,?_⟩
  rw [measure_toMeasurable,mean_bad_labels_eq_mean_event_measures_of_nullMeasurable μ n bad hmeas]
  simp_rw [hexch]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  have hn : n ≠ 0 := by have hj := j.isLt; omega
  rw [ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n),one_mul]

/-- The first bound in (N.6), before comparing the expected vertex
count to the actual modified-area budget. The count is over the original
failed vertices and the original cusp-label assignment. -/
theorem mean_bad_labels_le_expected_vertex_count {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (n K : ℕ) (β : ℝ≥0∞) (hβ : β ≠ ∞)
    (V : Ω → Type y) [∀ X, Fintype (V X)]
    (failure : ∀ X, Finset (V X)) (assign : ∀ X, Fin n → V X)
    (bad : Ω → Fin n → Prop)
    (hCount : ∀ X, ((failure X).card : ℝ≥0∞) ≤ β * (Fintype.card (V X) : ℝ≥0∞))
    (hMultiplicity : ∀ X v, ((Finset.univ : Finset (Fin n)).filter
      (fun j => assign X j = v)).card ≤ K)
    (hBad : ∀ X j, bad X j → assign X j ∈ failure X) :
    meanBadLabelFraction μ n bad ≤
      (n : ℝ≥0∞)⁻¹ * (((K : ℝ≥0∞) * β) * ∫⁻ X, (Fintype.card (V X) : ℝ≥0∞) ∂μ) := by
  classical
  have hPoint (X : Ω) : ((Finset.univ.filter (bad X)).card : ℝ≥0∞) ≤
      ((K : ℝ≥0∞) * β) * (Fintype.card (V X) : ℝ≥0∞) := by
    have hCard := bad_label_card_le_failing_vertices (assign X) (failure X)
      (Finset.univ.filter (bad X)) (fun j hj => hBad X j (Finset.mem_filter.mp hj).2)
      (hMultiplicity X)
    calc
      _ ≤ (K : ℝ≥0∞) * ((failure X).card : ℝ≥0∞) := by exact_mod_cast hCard
      _ ≤ (K : ℝ≥0∞) * (β * (Fintype.card (V X) : ℝ≥0∞)) := mul_le_mul' le_rfl (hCount X)
      _ = _ := (mul_assoc _ _ _).symm
  unfold meanBadLabelFraction
  apply mul_le_mul' le_rfl
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) hβ)]
  exact lintegral_mono hPoint

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)

include MI Slices in
/-- The actual WP counting argument of (N.6). The deterministic hypotheses
are exactly the original triangle vertex packing, the planar effective
resistance estimate, and the pointwise comparison with intrinsic cusp
failure. The expected-area bound is derived on the same WP law. -/
theorem original_wp_bad_cusp_mean_bound (K : ℕ) (D c : ℝ) (hD : 0 < D) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_hn : 3 ≤ n) (hs : WP.Stable 0 n)
    (u : ℝ), 1 ≤ u → ∀
    (V : G.Moduli 0 n (fun _ => 0) → Type y)
    [_verticesFinite : ∀ X, Fintype (V X)]
    (graph : ∀ X, SimpleGraph (V X))
    (assign : ∀ X, Fin n → V X)
    (bad : G.Moduli 0 n (fun _ => 0) → Fin n → Prop),
    (∀ X, (Fintype.card (V X) : ℝ≥0∞) ≤ ENNReal.ofReal D * wpModifiedArea W hs X) →
    (∀ X, ((resistanceFailureVertices (graph X) c u).card : ℝ≥0∞) ≤
      ENNReal.ofReal (c⁻¹ * resistanceFailureRate u) * (Fintype.card (V X) : ℝ≥0∞)) →
    (∀ X v, ((Finset.univ : Finset (Fin n)).filter (fun j => assign X j = v)).card ≤ K) →
    (∀ X j, bad X j → assign X j ∈ resistanceFailureVertices (graph X) c u) →
    meanBadLabelFraction (wpProbability G 0 n) n bad ≤ ENNReal.ofReal (C * resistanceFailureRate u) := by
  obtain ⟨A,hA,harea⟩ := wpModifiedArea_sphere_lintegral_bound W T MI Slices
  let B : ℝ := (K:ℝ)*c⁻¹*D
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨max 1 (B*A),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro n hn hs u hu V verticesFinite graph assign bad hvertices hfail hmult hbad
  let r := resistanceFailureRate u
  have hr : 0 ≤ r := mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one hu) _)
    (Real.log_nonneg hu)
  let b := ENNReal.ofReal (B*r)
  let β := ENNReal.ofReal (c⁻¹ * r)
  have hExpected : (∫⁻ X, (Fintype.card (V X) : ℝ≥0∞) ∂wpProbability G 0 n) ≤
      ENNReal.ofReal D * ENNReal.ofReal (A*n) := by
    calc
      _ ≤ ∫⁻ X, ENNReal.ofReal D * wpModifiedArea W hs X ∂wpProbability G 0 n :=
        lintegral_mono hvertices
      _ = ENNReal.ofReal D * ∫⁻ X, wpModifiedArea W hs X ∂wpProbability G 0 n :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul' le_rfl (harea n hn hs)
  have hRate := mean_bad_labels_le_expected_vertex_count (wpProbability G 0 n) n K β
    ENNReal.ofReal_ne_top V (fun X => resistanceFailureVertices (graph X) c u)
    assign bad hfail hmult hbad
  have hbCoeff : (K : ℝ≥0∞) * β * ENNReal.ofReal D = b := by
    have he : B*r = (K:ℝ)*(c⁻¹*r)*D := by dsimp [B]; ring
    dsimp only [b,β]
    rw [he,ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg K)
      (mul_nonneg (inv_nonneg.mpr hc.le) hr)),ENNReal.ofReal_mul (Nat.cast_nonneg K),
      ENNReal.ofReal_natCast]
  have hnorm : (n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast (show n ≠ 0 by omega)) (ENNReal.natCast_ne_top n)
  calc
    _ ≤ (n : ℝ≥0∞)⁻¹ * (((K : ℝ≥0∞) * β) *
        ∫⁻ X, (Fintype.card (V X) : ℝ≥0∞) ∂wpProbability G 0 n) := hRate
    _ ≤ (n : ℝ≥0∞)⁻¹ * (b * ENNReal.ofReal (A*n)) := by
      apply mul_le_mul' le_rfl
      calc
        _ ≤ ((K : ℝ≥0∞) * β) * (ENNReal.ofReal D * ENNReal.ofReal (A*n)) :=
          mul_le_mul' le_rfl hExpected
        _ = _ := by rw [← hbCoeff]; ac_rfl
    _ = b * ENNReal.ofReal A := by
      rw [ENNReal.ofReal_mul hA.le,ENNReal.ofReal_natCast]
      calc
        _ = ((n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)) * (b * ENNReal.ofReal A) := by ac_rfl
        _ = _ := by rw [hnorm,one_mul]
    _ = ENNReal.ofReal (B*A*r) := by
      dsimp only [b]
      rw [←ENNReal.ofReal_mul (mul_nonneg hB hr)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)

end WP.V5.Spectral.PlanarCutoffs
