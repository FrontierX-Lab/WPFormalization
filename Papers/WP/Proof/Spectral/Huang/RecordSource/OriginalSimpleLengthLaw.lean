import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalSimpleKernel
import Papers.WP.Proof.Geometry.SimpleSmallWaist.OneEdgeKernel
import Papers.WP.Proof.Spectral.Huang.Nonsimple.ActualCoefficientMeasurability
import Papers.WP.Proof.Spectral.Huang.Envelope.HuangEnvelopeComplete

/-! Exact WP unfolding of the actual simple-primitive length law. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
namespace WP.V5.Spectral.SimpleOneEdge

open WP WP.External WP.RandomGeometry WP.V5.Stage1.SmallWaist
open WP.V5.Stage1.PositivePlanar.Weighted Set MeasureTheory Finset
open scoped ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

open scoped Classical in
/-- The source sum reads the original short simple primitive catalogue. -/
def originalSimpleLengthSum (X : G.Moduli g n (fun _ => 0)) (R : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ γ ∈ (H.shortPrimitive X R).filter H.simple, f (H.length γ)

open scoped Classical in
private abbrev OrbitIndex (X : G.Moduli g n (fun _ => 0)) :=
  Σ o : T.Orbit g n 1, {γ : Fin 1 → H.Primitive g n X // T.orbitMem o X γ}

open scoped Classical in
private def simpleIndexEquiv (X : G.Moduli g n (fun _ => 0)) :
    OrbitIndex T X ≃ {γ : H.Primitive g n X // H.simple γ} := by
  let readout (p : OrbitIndex T X) : {γ : H.Primitive g n X // H.simple γ} :=
    ⟨p.2.val 0, T.orbit_simple p.1 X p.2.val p.2.property 0⟩
  apply Equiv.ofBijective readout
  constructor
  · rintro ⟨o, γ⟩ ⟨p, τ⟩ h
    have h0 : γ.val 0 = τ.val 0 := congrArg Subtype.val h
    have hp : γ.val = τ.val := funext fun i => by rw [Fin.eq_zero i, h0]
    have ho := T.orbit_partition X γ.val (T.orbit_injective o X γ.val γ.property)
      (T.orbit_simple o X γ.val γ.property) (T.orbit_disjoint o X γ.val γ.property)
    obtain ⟨j, _, hj⟩ := ho
    have hjp : p = j := hj p (hp ▸ τ.property)
    have hjo : o = j := hj o γ.property
    have he : o = p := hjo.trans hjp.symm
    cases he
    have hEq : γ = τ := Subtype.ext hp
    cases hEq
    rfl
  · intro γ
    let q : Fin 1 → H.Primitive g n X := fun _ => γ.val
    obtain ⟨o, ho, _⟩ := T.orbit_partition X q (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => γ.property) (fun i j h => (h (Subsingleton.elim i j)).elim)
    exact ⟨⟨o, ⟨q, ho⟩⟩, rfl⟩

set_option maxHeartbeats 0 in
-- The comparison reindexes the original simple length law and its WP slices.
open scoped Classical in
private theorem simple_length_sum_eq_orbit (X : G.Moduli g n (fun _ => 0))
    (R : ℝ) (f : ℝ → ℝ≥0∞) :
    originalSimpleLengthSum (H := H) X R f =
      ∑ o : T.Orbit g n 1, T.orbitSum o (lengthTest R f) X := by
  let S := (H.shortPrimitive X R).filter H.simple
  let U : Finset {γ : H.Primitive g n X // H.simple γ} :=
    S.attach.map ⟨fun (γ : ↥S) => ⟨γ.val, (mem_filter.mp γ.property).2⟩,
      fun a b h => Subtype.ext (show a.val = b.val from congrArg
        (fun γ : {γ : H.Primitive g n X // H.simple γ} => γ.val) h)⟩
  let F (γ : {γ : H.Primitive g n X // H.simple γ}) : ℝ≥0∞ :=
    (Iic R).indicator f (H.length γ.val)
  have hFin : (∑' γ, F γ) = ∑ γ ∈ U, F γ := by
    apply tsum_eq_sum
    intro γ hγ
    apply indicator_of_notMem
    intro hL
    have hS : γ.val ∈ S := mem_filter.mpr
      ⟨(H.mem_shortPrimitive X R γ.val).mpr hL, γ.property⟩
    apply hγ
    exact mem_map.mpr ⟨⟨γ.val, hS⟩, mem_attach _ _, Subtype.ext rfl⟩
  calc
    _ = ∑ γ ∈ U, F γ := by
      unfold originalSimpleLengthSum U
      rw [sum_map, ← sum_attach S]
      apply sum_congr rfl
      intro γ _
      have hL : H.length γ.val ∈ Iic R :=
        (H.mem_shortPrimitive X R γ.val).mp (mem_filter.mp γ.property).1
      change f (H.length γ.val) = (Iic R).indicator f (H.length γ.val)
      exact (indicator_of_mem hL f).symm
    _ = ∑' γ, F γ := hFin.symm
    _ = ∑' p : OrbitIndex T X, lengthTest R f (fun i => H.length (p.2.val i)) := by
      exact (simpleIndexEquiv T X).tsum_eq F |>.symm
    _ = _ := by rw [ENNReal.tsum_sigma', tsum_fintype]; rfl

open scoped Classical in
include MI in
/-- The finite simple-primitive length sum is measurable at every signature.
The orbit catalogue and measurability suffice even at the exceptional
orbifold signatures. -/
theorem actual_wp_simple_length_sum_measurable (R : ℝ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      originalSimpleLengthSum (H := H) X R f) := by
  simp_rw [simple_length_sum_eq_orbit T]
  exact Finset.measurable_fun_sum _ (fun o _ =>
    MI.orbitSum_measurable o _ (lengthTest_measurable R f hf))

open scoped Classical in
private theorem boundaryProduct_clamped_measurable (o : T.Orbit g n 1) :
    Measurable (fun x : ℝ => (T.cut o).volumeProduct G (fun _ => max 0 x)) := by
  unfold MulticurveCutData.volumeProduct
  apply Finset.measurable_fun_prod
  intro c _
  apply RetainedProof.wpVolume_comp_measurable G _ _ (T.cut_stable o c)
  · apply Measurable.of_eval
    intro i
    unfold MulticurveCutData.boundaryLengths
    split
    · exact measurable_const
    · exact measurable_const.max measurable_id
  · intro x
    exact (T.cut o).boundaryLengths_nonneg _ (fun _ => le_max_left _ _) c

open scoped Classical in
private lemma coefficient_finite (o : T.Orbit g n 1) : T.coefficient o ≠ ⊤ := by
  unfold MulticurveTopology.coefficient
  exact ENNReal.inv_ne_top.mpr (by exact_mod_cast (T.cut o).orientationStabilizerIndex_pos.ne')

open scoped Classical in
/-- The normalized complementary-volume factor of every single cut,
including both types and the actual symmetry and cusp-label weights. -/
def originalSingleCutDensity (g n : ℕ) (x : ℝ) : ℝ :=
  (∑ o : T.Orbit g n 1, (T.coefficient o).toReal *
    (T.cut o).volumeProduct G (fun _ => max 0 x)) / cuspVolume G g n

open scoped Classical in
/-- The complete complementary factor is measurable on the physical line. -/
theorem originalSingleCutDensity_measurable (g n : ℕ) :
    Measurable (originalSingleCutDensity T g n) := by
  unfold originalSingleCutDensity
  exact (Finset.measurable_fun_sum _ (fun o _ =>
    measurable_const.mul (boundaryProduct_clamped_measurable T o))).div_const _

set_option maxHeartbeats 0 in
-- The comparison reindexes the original simple length law and its WP slices.
open scoped Classical in
include MI in
/-- Exact simple-primitive length law from the complete actual orbit sum,
including genus zero and every stable signature of the integration theorem. -/
theorem actual_wp_simple_length_lintegral_complementary (hSt : Stable g n)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0)) (R : ℝ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => originalSimpleLengthSum (H := H) X R f) ∧
    (∫⁻X : G.Moduli g n (fun _ => 0), originalSimpleLengthSum (H := H) X R f ∂wpProbability G g n) =
      ∫⁻x in Icc 0 R, f x * ENNReal.ofReal
        (x * originalSingleCutDensity T g n x) := by
  have hV₂ := (G.finite_volume g n _ hSt (fun _ => le_rfl))
  have hMass : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (cuspVolume G g n) :=
    (ENNReal.ofReal_toReal hV₂).symm
  refine ⟨actual_wp_simple_length_sum_measurable T MI R f hf, ?_⟩
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := G.wpMeasure g n (fun _ => 0) univ))
    with hZero | hV
  · change 0 = cuspVolume G g n at hZero
    have hz : G.wpMeasure g n (fun _ => 0) = 0 := Measure.measure_univ_eq_zero.mp (by
      rw [hMass, ← hZero, ENNReal.ofReal_zero])
    simp only [wpProbability, hz, smul_zero, lintegral_zero_measure,
      originalSingleCutDensity, ← hZero, div_zero,
      mul_zero, ENNReal.ofReal_zero, lintegral_zero]
  change 0 < cuspVolume G g n at hV
  let C (o : T.Orbit g n 1) := (T.coefficient o).toReal
  let W (o : T.Orbit g n 1) (x : ℝ) := (T.cut o).volumeProduct G (fun _ => max 0 x)
  let K (x : ℝ) := ∑ o, C o * W o x
  have hW (o : T.Orbit g n 1) (x : ℝ) : 0 ≤ W o x := by
    unfold W MulticurveCutData.volumeProduct wpVolume
    exact prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hTest := lengthTest_measurable R f hf
  have hMeas (o : T.Orbit g n 1) := MI.orbitSum_measurable o (lengthTest R f) hTest
  simp_rw [simple_length_sum_eq_orbit T]
  rw [wpProbability, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum _ (fun o _ =>
    hMeas o)]
  have hOne (o : T.Orbit g n 1) :
      (∫⁻X : G.Moduli g n (fun _ => 0), T.orbitSum o (lengthTest R f) X ∂G.wpMeasure g n
        (fun _ => 0)) =
        ∫⁻x in Icc 0 R, f x * ENNReal.ofReal (x * (C o * W o x)) := by
    rw [MI.orbit_integral o hSt h11 h20 _ hTest,
      one_edge_scalar_integral, ← lintegral_const_mul' _ _ (coefficient_finite T o)]
    apply setLIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hC : ENNReal.ofReal (C o) = T.coefficient o := ENNReal.ofReal_toReal
      (coefficient_finite T o)
    have hV' : W o x = (T.cut o).volumeProduct G (fun _ => x) := by simp [W, max_eq_right hx.1]
    dsimp only
    rw [← hV', ← hC, ENNReal.ofReal_mul hx.1, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    ac_rfl
  simp_rw [hOne]
  have hM (o : T.Orbit g n 1) : Measurable (fun x : ℝ => f x * ENNReal.ofReal (x * (C o * W
    o x))) :=
    hf.mul ((measurable_id.mul (measurable_const.mul (boundaryProduct_clamped_measurable T
      o))).ennreal_ofReal)
  rw [← lintegral_finsetSum _ (fun o _ => hM o)]
  rw [hMass, ← ENNReal.ofReal_inv_of_pos hV, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  have hRealSum (s : Finset (T.Orbit g n 1)) :
      (∑ o ∈ s, ENNReal.ofReal (x * (C o * W o x))) =
        ENNReal.ofReal (∑ o ∈ s, x * (C o * W o x)) := by
    have hNonneg (o : T.Orbit g n 1) : 0 ≤ x * (C o * W o x) :=
      mul_nonneg hx.1 (mul_nonneg ENNReal.toReal_nonneg (hW o x))
    induction s using Finset.induction_on with
    | empty => simp
    | @insert o s ho ih =>
      rw [sum_insert ho, sum_insert ho, ih, ENNReal.ofReal_add (hNonneg o)
        (sum_nonneg fun j _ => hNonneg j)]
  have hsum : (∑ o : T.Orbit g n 1, f x * ENNReal.ofReal (x * (C o * W o x))) =
      f x * ENNReal.ofReal (x * K x) := by
    rw [← Finset.mul_sum, hRealSum, ← Finset.mul_sum]
  rw [hsum, mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hV.le)]
  have he : (cuspVolume G g n)⁻¹ * (x * K x) =
      x * originalSingleCutDensity T g n x := by
    change (cuspVolume G g n)⁻¹ * (x * K x) = x * (K x / cuspVolume G g n)
    ring
  rw [he]

open scoped Classical in
include MI in
/-- Every nonnegative Borel length test on the original short simple
primitives integrates with the exact source density. -/
theorem actual_wp_simple_length_lintegral_stable (hg : 1 ≤ g) (hSt : Stable g n)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0)) (R : ℝ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => originalSimpleLengthSum (H := H) X R f) ∧
    (∫⁻X : G.Moduli g n (fun _ => 0), originalSimpleLengthSum (H := H) X R f ∂wpProbability G g n) =
      ∫⁻x in Icc 0 R, f x * ENNReal.ofReal
        (x / 2 * (huangNonseparatingKernel G g n x + orderedSeparatingTail G g n 0 x)) := by
  obtain ⟨hM, hLaw⟩ := actual_wp_simple_length_lintegral_complementary T MI hSt h11 h20 R f hf
  refine ⟨hM, hLaw.trans ?_⟩
  apply setLIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  have hD : originalSingleCutDensity T g n x =
      (1 / 2 : ℝ) * (huangNonseparatingKernel G g n x + orderedSeparatingTail G g n 0 x) := by
    simpa only [originalSingleCutDensity, max_eq_right hx.1] using
      actual_simple_one_edge_kernel_stable T g n hg hSt x hx.1
  rw [hD, show x * ((1 / 2 : ℝ) * (huangNonseparatingKernel G g n x +
      orderedSeparatingTail G g n 0 x)) =
    x / 2 * (huangNonseparatingKernel G g n x + orderedSeparatingTail G g n 0 x) by ring]

open scoped Classical in
include MI in
theorem actual_wp_simple_length_lintegral (hg : 3 ≤ g) (R : ℝ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => originalSimpleLengthSum (H := H) X R f) ∧
    (∫⁻ X : G.Moduli g n (fun _ => 0), originalSimpleLengthSum (H := H) X R f
      ∂wpProbability G g n) =
      ∫⁻ x in Icc 0 R, f x * ENNReal.ofReal
        (x / 2 * (huangNonseparatingKernel G g n x + orderedSeparatingTail G g n 0 x)) := by
  have h11 : (g, n) ≠ (1, 1) := fun h => by
    have : g = 1 := congrArg Prod.fst h
    omega
  have h20 : (g, n) ≠ (2, 0) := fun h => by
    have : g = 2 := congrArg Prod.fst h
    omega
  exact actual_wp_simple_length_lintegral_stable T MI
    (by omega) (by unfold Stable; omega) h11 h20 R f hf

open scoped Classical in
include MI in
/-- The exact simple-primitive law at every stable signature covered by the
ordinary cut integration. The nonseparating term is absent on the
sphere, and both sectors use the actual WP law and the actual cut volumes. -/
theorem actual_wp_simple_length_lintegral_all_stable (hst : Stable g n)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0))
    (R : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      originalSimpleLengthSum (H := H) X R f) ∧
    (∫⁻ X : G.Moduli g n (fun _ => 0), originalSimpleLengthSum (H := H) X R f
      ∂wpProbability G g n) =
      ∫⁻ x in Icc 0 R, f x * ENNReal.ofReal (x / 2 *
        ((if g = 0 then 0 else huangNonseparatingKernel G g n x) +
          orderedSeparatingTail G g n 0 x)) := by
  by_cases hg : g = 0
  · subst g
    obtain ⟨hm, he⟩ := actual_wp_simple_length_lintegral_complementary T MI hst h11 h20 R f hf
    refine ⟨hm, he.trans ?_⟩
    apply setLIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hD : originalSingleCutDensity T 0 n x =
        (1 / 2 : ℝ) * orderedSeparatingTail G 0 n 0 x := by
      simpa only [originalSingleCutDensity, max_eq_right hx.1] using
        actual_sphere_simple_one_edge_kernel T n x hx.1
    dsimp only
    rw [hD, ite_eq_left (show (0 : ℕ) = 0 from rfl), zero_add]
    congr 2
    ring
  · simpa only [ite_eq_right hg] using
      actual_wp_simple_length_lintegral_stable T MI (by omega) hst h11 h20 R f hf

end WP.V5.Spectral.SimpleOneEdge
