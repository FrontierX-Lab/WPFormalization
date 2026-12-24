import Papers.WP.Proof.Local.ActualAnnularSimpleMean.Source
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.ExceptionalLengthMoments
import Papers.WP.Proof.Local.AnnularSecondMoment.Catalogue
import Papers.WP.Proof.Local.RawRootedFibre.Objects
import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.FixedCutVolumePolynomial
import Papers.WP.Proof.RandomGeometry.PantsBoxLintegral

/-! The literal annular WP expectation in (W.8), with an actual one-edge
cut, its orientation-stabilizer index and the physical length Jacobian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal

namespace WP.V5.AnnularMean
open WP.External WP.RandomGeometry WP.Critical WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.V5.Local.AnnularVariance
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.AnnularBorel WP.V5.Stage1.AnnularBound WP.V5.Stage1.CyclicModels
open WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP.V5.Stage1.SimpleFirstMean WP.V5.Local.TupleIntegral WP.V5.RawFibre

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {g n : ℕ}

/-- A single unoriented waist has either one or two admissible oriented
side assignments in the full orbifold cut-volume convention. -/
theorem single_cut_symmetry (D : MulticurveCutData n 1) :
    D.orientationStabilizerIndex = 1 ∨ D.orientationStabilizerIndex = 2 := by
  have hpos := D.orientationStabilizerIndex_pos
  have hle : D.orientationStabilizerIndex ≤ 2 := by
    unfold MulticurveCutData.orientationStabilizerIndex
    simpa using (Nat.card_le_card_of_injective
      (Subtype.val : {b : Fin 1 → Bool // D.FlipPreserves b} → Fin 1 → Bool)
      Subtype.val_injective)
  omega

private theorem physical_waist_integrable (D : MulticurveCutData n 1)
    (hD : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c)) (R : ℝ)
    (q : ℝ → ℝ) (hq : Measurable q) (C : ℝ) (hb : ∀ L ∈ Icc 0 R, |q L| ≤ C) :
    IntegrableOn (fun L => q L*L*D.volumeProduct G (fun _ => L)) (Icc 0 R) := by
  let Q := fun L : ℝ => L*actualCutVolumePolynomial G D (fun _ => L)
  have hQ : Continuous Q := by
    apply continuous_id.mul
    exact (actualCutVolumePolynomial_continuous G D).comp (continuous_pi (fun _ => continuous_id))
  have hi : IntegrableOn (fun L => q L*Q L) (Icc 0 R) := by
    apply Integrable.mono' (hQ.integrableOn_Icc.norm.const_mul C)
      (hq.mul hQ.measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
    change ‖q L*Q L‖ ≤ C*‖Q L‖
    rw [norm_mul,Real.norm_eq_abs (q L)]
    exact mul_le_mul_of_nonneg_right (hb L hL) (norm_nonneg (Q L))
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
  dsimp only [Q]
  rw [volumeProduct_eq_actualCutVolumePolynomial G D hD _ (fun _ => hL.1),mul_assoc]

private theorem physical_waist_orthant (D : MulticurveCutData n 1) (R : ℝ)
    (q : ℝ → ℝ) (hq0 : ∀ L, 0 ≤ q L) :
    (∫⁻ x : Fin 1 → ℝ in {x | ∀ i, 0 ≤ x i},
       (cutLengthTest 1 R x*ENNReal.ofReal (q (x 0))) *
         ENNReal.ofReal (D.volumeProduct G x)*∏ i, ENNReal.ofReal (x i)) =
    ∫⁻ L in Icc 0 R, ENNReal.ofReal (q L*L*D.volumeProduct G (fun _ => L)) := by
  let F := fun L : ℝ => ENNReal.ofReal (q L*L*D.volumeProduct G (fun _ => L))
  have hcut : (fun x : Fin 1 → ℝ => cutLengthTest 1 R x*ENNReal.ofReal (q (x 0)) *
      ENNReal.ofReal (D.volumeProduct G x)*∏ i, ENNReal.ofReal (x i)) =
      fun x => (if ∀ i, x i ≤ R then (1 : ℝ≥0∞) else 0) *
        (ENNReal.ofReal (q (x 0))*ENNReal.ofReal (D.volumeProduct G x)*∏ i, ENNReal.ofReal (x i)) := by
    funext x
    by_cases hn : ∀ i, 0 ≤ x i
    · by_cases hu : ∀ i, x i ≤ R
      · have hmem : x ∈ cutLengthBox 1 R := ⟨hn,hu⟩
        simp only [cutLengthTest, indicator_of_mem hmem, ite_eq_left hu, one_mul, mul_assoc]
      · have hmem : x ∉ cutLengthBox 1 R := fun h => hu h.2
        simp only [cutLengthTest, indicator_of_notMem hmem, ite_eq_right hu, zero_mul]
    · have hz : x 0 ≤ 0 := by
        apply le_of_not_ge
        intro h
        exact hn (fun i => Fin.eq_zero i ▸ h)
      simp [ENNReal.ofReal_eq_zero.mpr hz]
  rw [hcut,pants_lintegral_orthant_upper,pantsBoxMeasure_eq_restrict]
  have hmain : (∫⁻ x : Fin 1 → ℝ in Icc (0 : Fin 1 → ℝ) (fun _ => R),
      ENNReal.ofReal (q (x 0))*ENNReal.ofReal (D.volumeProduct G x)*∏ i, ENNReal.ofReal (x i)) =
      ∫⁻ x : Fin 1 → ℝ in Icc (0 : Fin 1 → ℝ) (fun _ => R), F (x 0) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have h0 : 0 ≤ x 0 := hx.1 0
    have hx' : (fun _ : Fin 1 => x 0) = x := funext (fun i => Fin.eq_zero i ▸ rfl)
    dsimp only [F]
    rw [hx', ENNReal.ofReal_mul (mul_nonneg (hq0 _) h0),ENNReal.ofReal_mul (hq0 _),Fin.prod_univ_one]
    ac_rfl
  rw [hmain]
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hp : MeasurePreserving e volume volume := measurePreserving_piUnique (fun _ : Fin 1 => volume)
  have hpre : e ⁻¹' Icc 0 R = Icc (0 : Fin 1 → ℝ) (fun _ => R) := by
    ext x
    change (0 ≤ x 0 ∧ x 0 ≤ R) ↔ _
    exact ⟨fun h => ⟨fun i => Fin.eq_zero i ▸ h.1,fun i => Fin.eq_zero i ▸ h.2⟩,
      fun h => ⟨h.1 0,h.2 0⟩⟩
  change (∫⁻ x in Icc (0 : Fin 1 → ℝ) (fun _ => R), F (e x)) = ∫⁻ L in Icc 0 R, F L
  rw [← hpre,← lintegral_indicator (e.measurable measurableSet_Icc),← lintegral_indicator measurableSet_Icc]
  exact hp.lintegral_comp_emb e.measurableEmbedding (Icc 0 R |>.indicator F)

section Source

variable (A : AmbientRealization H) (hcA : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)

/-- The common rank-one length computation used by both the ordinary and
exceptional orbifold branches. -/
private abbrev WaistLengthLaw (R : ℝ) : Prop :=
  ∀ (o : T.Orbit g n 1) (q : ℝ → ℝ), Measurable q → (∀ L, 0 ≤ q L) →
    (∫⁻ X, T.orbitSum o (fun x => cutLengthTest 1 R x * ENNReal.ofReal (q (x 0))) X
      ∂G.wpMeasure g n (fun _ => 0)) =
      T.coefficient o * ∫⁻ L in Icc 0 R,
        ENNReal.ofReal (q L * L * (T.cut o).volumeProduct G (fun _ => L))

private abbrev WaistCatalogueLaw (R : ℝ) : Prop :=
  ∀ q : ℝ → ℝ≥0∞, Measurable q →
    Measurable (fun X : G.Moduli g n (fun _ => 0) => actualSimpleSum (A.model g n X) R q) ∧
    (∫⁻ X, actualSimpleSum (A.model g n X) R q ∂G.wpMeasure g n (fun _ => 0)) =
      ∫⁻ X, simpleSum H X R q ∂G.wpMeasure g n (fun _ => 0)

include MI in
private theorem ordinary_waist_length_law (hs : WP.Stable g n)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (R : ℝ) :
    WaistLengthLaw T (g := g) (n := n) R := by
  intro o q hq hq0
  have hw : Measurable (fun x : Fin 1 → ℝ => cutLengthTest 1 R x * ENNReal.ofReal (q (x 0))) :=
    (cutLengthTest_measurable 1 R).mul (hq.ennreal_ofReal.comp (measurable_pi_apply 0))
  rw [MI.orbit_integral o hs h11 h20 _ hw, physical_waist_orthant (T.cut o) R q hq0]

include MI in
private theorem same_source_waist_catalogue_law (AC : AmbientCurveCompatibility A T) (R : ℝ) :
    WaistCatalogueLaw A (g := g) (n := n) R := by
  intro q hq
  have hw : Measurable (fun x : Fin 1 → ℝ => cutLengthTest 1 R x * q (x 0)) :=
    (cutLengthTest_measurable 1 R).mul (hq.comp (measurable_pi_apply 0))
  have he (X : G.Moduli g n (fun _ => 0)) : actualSimpleSum (A.model g n X) R q =
      ∑ o : T.Orbit g n 1, T.orbitSum o (fun x => cutLengthTest 1 R x * q (x 0)) X :=
    (actual_simple_sum_eq A T AC X R q).trans (old_simple_catalogue T X R q).symm
  refine ⟨?_,lintegral_congr (fun X => actual_simple_sum_eq A T AC X R q)⟩
  rw [funext he]
  exact Finset.measurable_sum _ (fun o _ => MI.orbitSum_measurable o _ hw)

include MI in
private theorem exceptional_waist_length_law (hInput : ExceptionalWaistContinuousInput T)
    (hSmall : (g,n) = (1,1) ∨ (g,n) = (2,0)) (R : ℝ) :
    WaistLengthLaw T (g := g) (n := n) R := by
  intro o q hq hq0
  rw [actual_exceptional_rank_one_borel_lintegral T MI o hInput hSmall R _ hq.ennreal_ofReal]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
  rw [← ENNReal.ofReal_mul (hq0 L), mul_assoc]

include MI in
private theorem actual_waist_unnormalized_nonnegative (R : ℝ)
    (hSource : WaistCatalogueLaw A (g := g) (n := n) R)
    (hLength : WaistLengthLaw T (g := g) (n := n) R)
    (q : ℝ → ℝ) (hq : Measurable q) (hq0 : ∀ L, 0 ≤ q L) (C : ℝ)
    (hb : ∀ L ∈ Icc 0 R, |q L| ≤ C) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => actualSimpleSum (A.model g n X) R q)
      (G.wpMeasure g n (fun _ => 0)) ∧
    (∫ X : G.Moduli g n (fun _ => 0), actualSimpleSum (A.model g n X) R q
        ∂G.wpMeasure g n (fun _ => 0)) =
      ∑ o : T.Orbit g n 1, ((T.cut o).orientationStabilizerIndex : ℝ)⁻¹ *
        ∫ L in Icc 0 R, q L*L*(T.cut o).volumeProduct G (fun _ => L) := by
  let μ := G.wpMeasure g n (fun _ => 0)
  let N : G.Moduli g n (fun _ => 0) → ℝ := fun X => actualSimpleSum (A.model g n X) R q
  let φ : ℝ → ℝ≥0∞ := ENNReal.ofReal ∘ q
  have hφ : Measurable φ := ENNReal.measurable_ofReal.comp hq
  obtain ⟨hmeas,hTransfer⟩ := hSource φ hφ
  have hN0 : ∀ X, 0 ≤ N X := fun X => Finset.sum_nonneg (fun γ _ => hq0 _)
  have hNfun : (fun X : G.Moduli g n (fun _ => 0) => actualSimpleSum (A.model g n X) R φ) =
      fun X => ENNReal.ofReal (N X) := by
    funext X
    exact actualSimpleSum_ofReal _ _ q hq0
  have hN : Measurable N := by
    rw [hNfun] at hmeas
    simpa only [ENNReal.toReal_ofReal (hN0 _)] using hmeas.ennreal_toReal
  let w : (Fin 1 → ℝ) → ℝ≥0∞ := fun x => cutLengthTest 1 R x*φ (x 0)
  have hw : Measurable w := (cutLengthTest_measurable 1 R).mul (hφ.comp (measurable_pi_apply 0))
  let form : T.Orbit g n 1 → ℝ → ℝ := fun o L => q L*L*(T.cut o).volumeProduct G (fun _ => L)
  have hint (o : T.Orbit g n 1) : IntegrableOn (form o) (Icc 0 R) :=
    physical_waist_integrable (T.cut o) (T.cut_stable o) R q hq C hb
  have hnon (o : T.Orbit g n 1) : 0 ≤ᵐ[volume.restrict (Icc 0 R)] form o := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
    exact mul_nonneg (mul_nonneg (hq0 L) hL.1) (Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg))
  let a (o : T.Orbit g n 1) := (∫ L in Icc 0 R, form o L)
  have ha0 (o : T.Orbit g n 1) : 0 ≤ a o := integral_nonneg_of_ae (hnon o)
  have hmoment : (∫⁻ X, ENNReal.ofReal (N X) ∂μ) =
      ∑ o : T.Orbit g n 1, T.coefficient o * ENNReal.ofReal (a o) := by
    calc
      _ = ∫⁻ X, simpleSum H X R φ ∂μ := by rw [← hNfun]; exact hTransfer
      _ = ∫⁻ X, ∑ o : T.Orbit g n 1, T.orbitSum o w X ∂μ := by
        apply lintegral_congr
        intro X
        exact (old_simple_catalogue T X R φ).symm
      _ = _ := by
        rw [lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o w hw)]
        apply Finset.sum_congr rfl
        intro o _
        dsimp only [μ, w, φ, Function.comp_apply]
        rw [hLength o q hq hq0]
        exact congrArg (T.coefficient o * ·) (ofReal_integral_eq_lintegral_ofReal (hint o) (hnon o)).symm
  have hfinit (o : T.Orbit g n 1) : T.coefficient o * ENNReal.ofReal (a o) ≠ ⊤ := by
    apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
    apply ENNReal.inv_ne_top.mpr
    exact_mod_cast (T.cut o).orientationStabilizerIndex_pos.ne'
  have hBound : (∫⁻ X, ENNReal.ofReal (N X) ∂μ) ≠ ⊤ := by
    rw [hmoment]
    exact ENNReal.sum_ne_top.mpr (fun o _ => hfinit o)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hN.aestronglyMeasurable
      (Filter.Eventually.of_forall hN0)).mp hBound,?_⟩
  change (∫ X, N X ∂μ) = _
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hN0) hN.aestronglyMeasurable,
    hmoment, ENNReal.toReal_sum (fun o _ => hfinit o)]
  apply Finset.sum_congr rfl
  intro o _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha0 o), MulticurveTopology.coefficient,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

include MI in
private theorem actual_waist_unnormalized_signed (R : ℝ)
    (hSource : WaistCatalogueLaw A (g := g) (n := n) R)
    (hLength : WaistLengthLaw T (g := g) (n := n) R)
    (q : ℝ → ℝ) (hq : Measurable q) (C : ℝ) (hb : ∀ L ∈ Icc 0 R, |q L| ≤ C) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => actualSimpleSum (A.model g n X) R q)
      (G.wpMeasure g n (fun _ => 0)) ∧
    (∫ X : G.Moduli g n (fun _ => 0), actualSimpleSum (A.model g n X) R q
        ∂G.wpMeasure g n (fun _ => 0)) =
      ∑ o : T.Orbit g n 1, ((T.cut o).orientationStabilizerIndex : ℝ)⁻¹ *
        ∫ L in Icc 0 R, q L*L*(T.cut o).volumeProduct G (fun _ => L) := by
  let qp : ℝ → ℝ := fun L => max (q L) 0
  let qn : ℝ → ℝ := fun L => max (-q L) 0
  have hqp : Measurable qp := hq.max measurable_const
  have hqn : Measurable qn := hq.neg.max measurable_const
  have hp0 (L : ℝ) : 0 ≤ qp L := le_max_right _ _
  have hn0 (L : ℝ) : 0 ≤ qn L := le_max_right _ _
  have hpb (L) (hL : L ∈ Icc 0 R) : |qp L| ≤ C := by
    rw [abs_of_nonneg (hp0 L)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hb L hL)
  have hnb (L) (hL : L ∈ Icc 0 R) : |qn L| ≤ C := by
    rw [abs_of_nonneg (hn0 L)]
    exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hb L hL)
  obtain ⟨hip,hp⟩ := actual_waist_unnormalized_nonnegative A T MI R hSource hLength
    qp hqp hp0 C hpb
  obtain ⟨hin,hn⟩ := actual_waist_unnormalized_nonnegative A T MI R hSource hLength
    qn hqn hn0 C hnb
  have hqdiff (L : ℝ) : q L = qp L-qn L :=
    (WP.V5.Stage1.PositivePlanar.Weighted.positive_negative_identity _).symm
  have he : (fun X : G.Moduli g n (fun _ => 0) => actualSimpleSum (A.model g n X) R q) =
      fun X => actualSimpleSum (A.model g n X) R qp-actualSimpleSum (A.model g n X) R qn := by
    funext X
    unfold actualSimpleSum
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun γ _ => hqdiff _)
  refine ⟨he ▸ hip.sub hin,?_⟩
  rw [he, integral_sub hip hin, hp, hn, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro o _
  rw [← mul_sub, ← integral_sub
    (physical_waist_integrable (T.cut o) (T.cut_stable o) R qp hqp C hpb)
    (physical_waist_integrable (T.cut o) (T.cut_stable o) R qn hqn C hnb)]
  congr 1
  apply integral_congr_ae
  filter_upwards with L
  rw [← sub_mul,← sub_mul,← hqdiff L]

include MI in
/-- The actual unoriented WP waist expectation in revised (W.8), with the
printed physical scalar integral, one Jacobian factor `L`, and the complete
orbifold volumes of the cut components. -/
private theorem actual_waist_wp_mean_finite (R : ℝ)
    (hSource : WaistCatalogueLaw A (g := g) (n := n) R)
    (hLength : WaistLengthLaw T (g := g) (n := n) R)
    (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    let q := annularWeight R j f.val
    Integrable (fun X : G.Moduli g n (fun _ => 0) => actualSimpleSum (A.model g n X) R q)
      (wpProbability G g n) ∧
    (∫ X : G.Moduli g n (fun _ => 0), actualSimpleSum (A.model g n X) R q
        ∂wpProbability G g n) =
      ∑ o : T.Orbit g n 1, ((T.cut o).orientationStabilizerIndex : ℝ)⁻¹ *
        ∫ L in Icc 0 R, q L*L*((T.cut o).volumeProduct G (fun _ => L)/cuspVolume G g n) := by
  let q := annularWeight R j f.val
  obtain ⟨C,hC,hf⟩ := f.property.2
  obtain ⟨M,hM,hRange⟩ := uniform_borel_small_order_window_fibres R
  have hBound (L : ℝ) : |q L| ≤ M*C := by
    dsimp only [q]
    by_cases hL : 0 < L
    · rw [annularWeight_pos R j f.val L hL]
      by_cases hs : j ≤ 2
      · have hj' : j = 1 ∨ j = 2 := by omega
        simpa only [max_eq_left hC] using (hRange j hj' f.val f.property.1 C hf).2.2 ⟨L,hL⟩
      · rw [(window_fibres_vanish_above_two L hL R j (by omega) f.val).2, abs_zero]
        positivity
    · rw [annularWeight_nonpos R j f.val L (le_of_not_gt hL), abs_zero]
      positivity
  obtain ⟨hi,he⟩ := actual_waist_unnormalized_signed A T MI R hSource hLength q
    (measurable_annularWeight R j hj f.val f.property.1 C hf) (M*C) (fun L _ => hBound L)
  let μ := G.wpMeasure g n (fun _ => 0)
  change Integrable _ ((μ univ)⁻¹ • μ) ∧ _
  constructor
  · by_cases hμ : μ univ = 0
    · have hz : μ = 0 := Measure.measure_univ_eq_zero.mp hμ
      rw [hz, smul_zero]
      exact integrable_zero_measure
    · exact hi.smul_measure (ENNReal.inv_ne_top.mpr hμ)
  · rw [wpProbability, integral_smul_measure, he, ENNReal.toReal_inv, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    rw [mul_left_comm]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with L
    unfold cuspVolume wpVolume
    ring

include MI W0 Slices in
/-- Revised (W.8) on the original complete WP surface: the sum ranges over
all unoriented simple geodesics and consists of the literal cyclic-cover
integrals. The full orbifold normalization and physical waist length are
used on both sides. The registered Mirzakhani input covers the indicated
stable ambient signatures. -/
theorem actual_waist_wp_mean_w8 (hs : WP.Stable g n) (h11 : (g,n) ≠ (1,1))
    (h20 : (g,n) ≠ (2,0)) (R : ℝ) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    let q := annularWeight R j f.val
    let waist (X : G.Moduli g n (fun _ => 0)) :=
      ∑' γ : WP.V5.Stage1.PositiveTupleSplit.SimpleCurve (A.model g n X),
        hyperbolicSignedFibre ((A.model g n X).curves.length γ.val)
          ((A.model g n X).curves.representative γ.val).period_pos R j (extendWindowTest f.val)
    Integrable waist (wpProbability G g n) ∧
      (∫ X, waist X ∂wpProbability G g n) =
        ∑ o : T.Orbit g n 1, ((T.cut o).orientationStabilizerIndex : ℝ)⁻¹ *
          ∫ L in Icc 0 R, q L*L*((T.cut o).volumeProduct G (fun _ => L)/cuspVolume G g n) := by
  dsimp only
  simp_rw [source_annular_sum_eq _ R j hj f.val]
  exact actual_waist_wp_mean_finite A T MI R
    (fun q hq => actual_simple_nn_integral A hcA T MI W0 Slices hs h11 h20 R q hq)
    (ordinary_waist_length_law T MI hs h11 h20 R) j hj f

include MI in
/-- Revised (W.8) for every stable ambient signature. The two exceptional
rank-one laws are used only on continuous compactly supported length tests.
The actual frame integrals, Borel tests, zero face, short-curve cutoff and
signed WP probability calculation are consequences on the same source. -/
theorem actual_waist_wp_mean_w8_all_signatures (AC : AmbientCurveCompatibility A T)
    (hInput : ExceptionalWaistContinuousInput T) (hs : WP.Stable g n)
    (R : ℝ) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    let q := annularWeight R j f.val
    let waist (X : G.Moduli g n (fun _ => 0)) :=
      ∑' γ : WP.V5.Stage1.PositiveTupleSplit.SimpleCurve (A.model g n X),
        hyperbolicSignedFibre ((A.model g n X).curves.length γ.val)
          ((A.model g n X).curves.representative γ.val).period_pos R j (extendWindowTest f.val)
    Integrable waist (wpProbability G g n) ∧
      (∫ X, waist X ∂wpProbability G g n) =
        ∑ o : T.Orbit g n 1, ((T.cut o).orientationStabilizerIndex : ℝ)⁻¹ *
          ∫ L in Icc 0 R, q L*L*((T.cut o).volumeProduct G (fun _ => L)/cuspVolume G g n) := by
  dsimp only
  simp_rw [source_annular_sum_eq _ R j hj f.val]
  have hLength : WaistLengthLaw T (g := g) (n := n) R := by
    by_cases hSmall : (g,n) = (1,1) ∨ (g,n) = (2,0)
    · exact exceptional_waist_length_law T MI hInput hSmall R
    · exact ordinary_waist_length_law T MI hs (fun h => hSmall (Or.inl h)) (fun h => hSmall (Or.inr h)) R
  exact actual_waist_wp_mean_finite A T MI R (same_source_waist_catalogue_law A T MI AC R)
    hLength j hj f

end Source
end WP.V5.AnnularMean
