import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalSimpleLengthLaw
import Papers.WP.Proof.Spectral.Huang.RecordSource.SharpRepetitionComplete
import Papers.WP.Proof.Spectral.Huang.Identification.SeparatingBoundaryEnvelope
import Papers.WP.Proof.Spectral.Huang.Simple.SimpleKernelMeasurability

/-! The literal signed WP expectation of the original simple orbital sum. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
namespace WP.V5.Spectral.SimpleOneEdge

open WP WP.External Set MeasureTheory Finset Real
open WP.V5.Spectral.RetainedProof
open scoped ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

open scoped Classical in
private def simpleKernel (G : WeilPeterssonGeometry.{u, v} P) (g n : ℕ) (x : ℝ) : ℝ :=
  (if g = 0 then 0 else huangNonseparatingKernel G g n (max 0 x)) +
    orderedSeparatingTail G g n 0 (max 0 x)

open scoped Classical in
/-- The original sum restricted to simple unoriented primitives, retaining
each positive repetition with the same weight as the full orbital sum. -/
def originalSimpleOrbital (H : HyperbolicCurveGeometry.{u, v, w} G)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (f : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∑ γ ∈ (H.shortPrimitive X R).filter H.simple,
    ∑ ν ∈ Icc 1 ⌊R / H.length γ⌋₊,
      H.length γ * f ((ν : ℝ) * H.length γ) / sinh ((ν : ℝ) * H.length γ / 2)

open scoped Classical in
private def primitiveWeight (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Set.Ioi 0).indicator (fun x => ∑' j : ℕ,
    x * f (((j + 1 : ℕ) : ℝ) * x) / sinh (((j + 1 : ℕ) : ℝ) * x / 2)) x

open scoped Classical in
private theorem primitiveWeight_measurable (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (primitiveWeight f) := by
  unfold primitiveWeight
  apply Measurable.indicator _ measurableSet_Ioi
  apply Measurable.tsum
  intro j
  fun_prop

open scoped Classical in
private theorem primitiveWeight_nonneg (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∀ x, 0 ≤ primitiveWeight f x := by
  intro x
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [primitiveWeight, indicator_of_mem hx]
    have hx₀ : 0 < x := hx
    apply tsum_nonneg
    intro j
    exact div_nonneg (mul_nonneg hx₀.le (hf _)) (sinh_nonneg_iff.mpr (by positivity))
  · simp [primitiveWeight, indicator_of_notMem hx]

open scoped Classical in
private def positiveRepetition : ℕ ↪ ℕ := ⟨Nat.succ, fun _ _ h => Nat.succ.inj h⟩

open scoped Classical in
private lemma repeat_range_map (m : ℕ) :
    (range m).map positiveRepetition = Finset.Icc 1 m := by
  ext ν
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := mem_map.mp h
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j, mem_range.mp hj⟩
  · intro h
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp h
    exact mem_map.mpr ⟨ν - 1, mem_range.mpr (by omega), by change ν - 1 + 1 = ν; omega⟩

open scoped Classical in
private theorem primitiveWeight_finite (f : ℝ → ℝ) (R : ℝ)
    (hzero : ∀ x, R < |x| → f x = 0) (x : ℝ) (hx : 0 < x) :
    primitiveWeight f x = ∑ ν ∈ Icc 1 ⌊R / x⌋₊,
      x * f ((ν : ℝ) * x) / sinh ((ν : ℝ) * x / 2) := by
  rw [primitiveWeight, indicator_of_mem (show x ∈ Set.Ioi 0 from hx), ← repeat_range_map, sum_map]
  apply tsum_eq_sum
  intro j hj
  have hj' : ⌊R / x⌋₊ < j + 1 := by simp only [Finset.mem_range, not_lt] at hj; omega
  rw [huang_repetition_vanish f R hzero hx hj', mul_zero, zero_div]

open scoped Classical in
private theorem weight_density_eq (f K : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    primitiveWeight f x * (x / 2 * K x) = repetitionSeries f K x := by
  rw [primitiveWeight, indicator_of_mem (show x ∈ Set.Ioi 0 from hx), ← tsum_mul_right]
  unfold repetitionSeries
  apply tsum_congr
  intro j
  unfold repetitionTerm
  have hden : 0 < sinh (((j + 1 : ℕ) : ℝ) * x / 2) :=
    sinh_pos_iff.mpr (by positivity)
  field_simp [hden.ne']

open scoped Classical in
include T in
private theorem simpleKernel_measurable (hst : Stable g n) :
    Measurable (simpleKernel G g n) := by
  have he : simpleKernel G g n = fun x => 2 * originalSingleCutDensity T g n x := by
    funext x
    by_cases hg : g = 0
    · subst g
      have h := actual_sphere_simple_one_edge_kernel T n (max 0 x) (le_max_left _ _)
      have hzero : simpleKernel G 0 n x = orderedSeparatingTail G 0 n 0 (max 0 x) := by
        simp [simpleKernel]
      rw [hzero, originalSingleCutDensity, h]
      ring
    · have h := actual_simple_one_edge_kernel_stable T g n (by omega) hst
        (max 0 x) (le_max_left _ _)
      simp only [simpleKernel, ite_eq_right hg, originalSingleCutDensity]
      linarith
  rw [he]
  exact measurable_const.mul (originalSingleCutDensity_measurable T g n)

open scoped Classical in
private theorem simpleKernel_nonneg (x : ℝ) : 0 ≤ simpleKernel G g n x := by
  unfold simpleKernel
  apply add_nonneg
  · split
    · exact le_rfl
    · unfold huangNonseparatingKernel
      exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · unfold orderedSeparatingTail separatingWeight
    apply sum_nonneg
    intro q _
    split
    · exact div_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        ENNReal.toReal_nonneg
    · exact le_rfl

set_option maxHeartbeats 0 in
-- The original orbital integral uses the repeated length sum and its WP density.
open scoped Classical in
private theorem simpleKernel_bound (hs : Stable (g - 1) (n + 2)) (x : ℝ) (hx : 0 ≤ x) :
    simpleKernel G g n x ≤ simpleKernel G g n 0 * exp x := by
  have hxv : ∀ i, 0 ≤ Fin.append (fun _ : Fin n => 0) (fun _ : Fin 2 => x) i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp
    · simpa using hx
  have hxsum : (∑ i, Fin.append (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin 2 => x) i) / 2 = x := by
    rw [Fin.sum_univ_add]
    simp
  have hN := actual_stable_boundary_upper G (g - 1) (n + 2) hs (by omega) _ hxv
  rw [hxsum] at hN
  have hS := CoefficientIdentification.actual_ordered_separating_boundary_upper G g n 0 x hx
  by_cases hg : g = 0
  · simpa only [simpleKernel, ite_eq_left hg, zero_add, max_eq_right hx, max_self] using hS
  have hU : huangNonseparatingKernel G g n x ≤ huangNonseparatingKernel G g n 0 * exp x := by
    unfold huangNonseparatingKernel
    have hzero : Fin.append (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin 2 => 0) = fun _ => 0 := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    rw [hzero]
    change _ ≤ cuspVolume G (g - 1) (n + 2) / cuspVolume G g n * exp x
    have hmass : 0 ≤ cuspVolume G g n := ENNReal.toReal_nonneg
    exact (div_le_div_of_nonneg_right hN hmass).trans_eq (by ring)
  dsimp only [simpleKernel]
  simp only [ite_eq_right hg, max_eq_right hx, max_self]
  exact (add_le_add hU hS).trans_eq (by ring)

open scoped Classical in
include T in
private theorem original_repetition_integrable (hst : Stable g n)
    (f : ℝ → ℝ) (R B : ℝ) (hf : HuangTest f R B) :
    IntegrableOn (repetitionSeries f (simpleKernel G g n)) (Ioi 0) volume := by
  apply (RecordsProof.sharp_repetition_integral f (simpleKernel G g n) R B
    (simpleKernel G g n 0) 0 hf (simpleKernel_nonneg (G := G) (n := n) 0)
    (simpleKernel_measurable T hst) ?_).1
  have hs : Stable (g - 1) (n + 2) := by unfold Stable at hst ⊢; omega
  intro x hx
  rw [abs_of_nonneg (simpleKernel_nonneg (G := G) (g := g) (n := n) x), pow_zero, mul_one]
  exact simpleKernel_bound (G := G) (n := n) hs x hx.le


open scoped Classical in
private theorem primitiveWeight_zero_of_not_window {f : ℝ → ℝ} {R B : ℝ}
    (hf : HuangTest f R B) {x : ℝ} (hx : x ∉ Set.Icc 0 R) :
    primitiveWeight f x = 0 := by
  by_cases hx₀ : 0 < x
  · rw [primitiveWeight_finite f R hf.2.2.2.2.2 x hx₀]
    have hxR : R < x := lt_of_not_ge (fun h => hx ⟨hx₀.le, h⟩)
    have hfloor : ⌊R / x⌋₊ = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hx₀).mpr hxR)
    simp [hfloor]
  · exact indicator_of_notMem (show x ∉ Set.Ioi 0 from hx₀) _

set_option maxHeartbeats 0 in
-- The original orbital integral uses the repeated length sum and its WP density.
open scoped Classical in
include MI in
private theorem actual_original_simple_orbital_nonnegative (hst : Stable g n)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0))
    (f : ℝ → ℝ) (R B : ℝ) (hf : HuangTest f R B) (hnonneg : ∀ x, 0 ≤ f x) :
    Integrable (fun X => originalSimpleOrbital H (g := g) (n := n) X f R) (wpProbability G g n) ∧
    (∫ X, originalSimpleOrbital H (g := g) (n := n) X f R ∂wpProbability G g n) =
      repetitionIntegral f (simpleKernel G g n) := by
  let F (x : ℝ) := ENNReal.ofReal (primitiveWeight f x)
  let d (x : ℝ) := primitiveWeight f x * (x / 2 * simpleKernel G g n x)
  let A (X : G.Moduli g n (fun _ => 0)) := originalSimpleLengthSum (H := H) X R F
  have hF : Measurable F := (primitiveWeight_measurable f hf.2.2.1).ennreal_ofReal
  have hweight := primitiveWeight_nonneg f hnonneg
  obtain ⟨hA, hLBase⟩ := actual_wp_simple_length_lintegral_all_stable T MI hst h11 h20 R F hF
  have hL : (∫⁻ X, A X ∂wpProbability G g n) = ∫⁻ x in Set.Icc 0 R, ENNReal.ofReal (d x) := by
    rw [hLBase]
    apply setLIntegral_congr_fun measurableSet_Icc
    intro x hx
    change F x * ENNReal.ofReal (x / 2 * ((if g = 0 then 0 else huangNonseparatingKernel G g n x) +
      orderedSeparatingTail G g n 0 x)) = ENNReal.ofReal (d x)
    dsimp only [F]
    rw [← ENNReal.ofReal_mul (hweight x)]
    simp only [d, simpleKernel, max_eq_right hx.1]
  have hD (x : ℝ) (hx : x ∈ Set.Ioi 0) : d x = repetitionSeries f (simpleKernel G g n) x :=
    weight_density_eq f _ hx
  have hNonPos (x : ℝ) (hx : x ∉ Set.Ioi 0) : d x = 0 := by
    unfold d primitiveWeight
    rw [indicator_of_notMem hx, zero_mul]
  have hintD : Integrable d := ((original_repetition_integrable T hst f R B hf).congr_fun
    (fun x hx => (hD x hx).symm) measurableSet_Ioi).integrable_of_forall_notMem_eq_zero hNonPos
  have htop : (∫⁻ X, A X ∂wpProbability G g n) ≠ ⊤ := by
    rw [hL]
    exact hintD.integrableOn.setLIntegral_lt_top.ne
  have horb : (fun X => originalSimpleOrbital H (g := g) (n := n) X f R)
    = fun X => (A X).toReal := by
    funext X
    unfold A originalSimpleLengthSum originalSimpleOrbital
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    apply sum_congr rfl
    intro γ _
    rw [ENNReal.toReal_ofReal (hweight _)]
    exact (primitiveWeight_finite f R hf.2.2.2.2.2 _ (H.length_pos γ)).symm
  refine ⟨horb ▸ integrable_toReal_of_lintegral_ne_top hA.aemeasurable htop, ?_⟩
  have hnd : ∀ᵐ x ∂volume.restrict (Set.Icc 0 R), 0 ≤ d x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (hweight x) (mul_nonneg (by linarith [hx.1])
      (simpleKernel_nonneg (G := G) (g := g) (n := n) x))
  rw [horb, integral_toReal hA.aemeasurable (ae_lt_top hA htop), hL,
    ← integral_eq_lintegral_of_nonneg_ae hnd hintD.integrableOn.aestronglyMeasurable]
  have hCut (x : ℝ) (hx : x ∉ Set.Icc 0 R) : d x = 0 := by
    dsimp only [d]
    rw [primitiveWeight_zero_of_not_window hf hx, zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hCut,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hNonPos, repetitionIntegral]
  exact setIntegral_congr_fun measurableSet_Ioi hD

open scoped Classical in
private theorem test_positive_part {f : ℝ → ℝ} {R B : ℝ} (hf : HuangTest f R B) :
    HuangTest (fun x => max (f x) 0) R B := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1.max measurable_const, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · exact congrArg (fun y => max y 0) (hf.2.2.2.1 x)
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hf.2.2.2.2.1 x)) hf.2.1
  · simp [hf.2.2.2.2.2 x hx]

open scoped Classical in
private theorem test_negative_part {f : ℝ → ℝ} {R B : ℝ} (hf : HuangTest f R B) :
    HuangTest (fun x => max (-f x) 0) R B := by
  apply test_positive_part
  exact ⟨hf.1, hf.2.1, hf.2.2.1.neg, fun x => congrArg Neg.neg (hf.2.2.2.1 x),
    fun x => by simpa only [abs_neg] using hf.2.2.2.2.1 x,
    fun x hx => by simp [hf.2.2.2.2.2 x hx]⟩

open scoped Classical in
private theorem subtract_test_parts (z : ℝ) : max z 0 - max (-z) 0 = z := by
  rcases le_total z 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

open scoped Classical in
include MI in
/-- The original simple orbital statistic is Borel at every signature,
with all positive repetitions and their original signed weights. -/
theorem actual_original_simple_orbital_measurable (f : ℝ → ℝ) (R : ℝ)
    (hf : Measurable f) (hzero : ∀ x, R < |x| → f x = 0) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => originalSimpleOrbital H X f R) := by
  let W := primitiveWeight f
  let P (x : ℝ) := ENNReal.ofReal (max (W x) 0)
  let N (x : ℝ) := ENNReal.ofReal (max (-W x) 0)
  have hm := primitiveWeight_measurable f hf
  have hP := (actual_wp_simple_length_sum_measurable T MI (g := g) (n := n) R P
    (hm.max measurable_const).ennreal_ofReal).ennreal_toReal
  have hN := (actual_wp_simple_length_sum_measurable T MI (g := g) (n := n) R N
    (hm.neg.max measurable_const).ennreal_ofReal).ennreal_toReal
  convert hP.sub hN using 1
  funext X
  unfold originalSimpleLengthSum originalSimpleOrbital
  simp only [P, N, Pi.sub_apply]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro γ _
  rw [ENNReal.toReal_ofReal (le_max_right (W (H.length γ)) 0),
    ENNReal.toReal_ofReal (le_max_right (-W (H.length γ)) 0),
    subtract_test_parts]
  exact (primitiveWeight_finite f R hzero _ (H.length_pos γ)).symm

set_option maxHeartbeats 0 in
-- The original orbital integral uses the repeated length sum and its WP density.
open scoped Classical in
include MI in
/-- The actual signed source equation (J.14), with the canonical simple WP
cut, the printed (1/2) and every positive primitive repetition. -/
theorem actual_original_simple_orbital_integral_all_stable (hst : Stable g n)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0))
    (f : ℝ → ℝ) (R B : ℝ) (hf : HuangTest f R B) :
    Integrable (fun X => originalSimpleOrbital H (g := g) (n := n) X f R) (wpProbability G g n) ∧
    (∫ X, originalSimpleOrbital H (g := g) (n := n) X f R ∂wpProbability G g n) =
      ∫ x in Ioi 0, repetitionSeries f
        (fun y => (if g = 0 then 0 else huangNonseparatingKernel G g n y) +
          orderedSeparatingTail G g n 0 y) x := by
  let p (x : ℝ) := max (f x) 0
  let q (x : ℝ) := max (-f x) 0
  have hp : HuangTest p R B := test_positive_part hf
  have hq : HuangTest q R B := test_negative_part hf
  have hpEq := actual_original_simple_orbital_nonnegative T MI hst h11 h20 p R B hp
    (fun _ => le_max_right _ _)
  have hqEq := actual_original_simple_orbital_nonnegative T MI hst h11 h20 q R B hq
    (fun _ => le_max_right _ _)
  have hsplit (x : ℝ) : p x - q x = f x := subtract_test_parts (f x)
  have hOrb : (fun X => originalSimpleOrbital H (g := g) (n := n) X f R) =
      (fun X => originalSimpleOrbital H X p R - originalSimpleOrbital H X q R) := by
    funext X
    unfold originalSimpleOrbital
    rw [← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro γ _
    rw [← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro ν _
    rw [← sub_div, ← mul_sub, hsplit]
  refine ⟨hOrb ▸ hpEq.1.sub hqEq.1, ?_⟩
  rw [hOrb, integral_sub hpEq.1 hqEq.1, hpEq.2, hqEq.2]
  unfold repetitionIntegral
  rw [← integral_sub (original_repetition_integrable T hst p R B hp)
    (original_repetition_integrable T hst q R B hq)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx₀ : 0 < x := hx
  change repetitionSeries p (simpleKernel G g n) x - repetitionSeries q (simpleKernel G g n) x =
    repetitionSeries f (fun y => (if g = 0 then 0 else huangNonseparatingKernel G g n y) +
      orderedSeparatingTail G g n 0 y) x
  have hK : simpleKernel G g n x = (if g = 0 then 0 else huangNonseparatingKernel G g n x) +
      orderedSeparatingTail G g n 0 x := by simp only [simpleKernel, max_eq_right hx₀.le]
  rw [← weight_density_eq p _ hx₀, ← weight_density_eq q _ hx₀, ← weight_density_eq f _ hx₀,
    ← hK, ← sub_mul]
  congr 1
  rw [primitiveWeight_finite p R hp.2.2.2.2.2 x hx₀,
    primitiveWeight_finite q R hq.2.2.2.2.2 x hx₀, primitiveWeight_finite f R hf.2.2.2.2.2 x hx₀,
    ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro ν _
  rw [← sub_div, ← mul_sub, hsplit]

open scoped Classical in
include MI in
theorem actual_original_simple_orbital_integral_J14_stable (hg : 1 ≤ g) (hst : Stable g n)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0))
    (f : ℝ → ℝ) (R B : ℝ) (hf : HuangTest f R B) :
    Integrable (fun X => originalSimpleOrbital H (g := g) (n := n) X f R) (wpProbability G g n) ∧
    (∫ X, originalSimpleOrbital H (g := g) (n := n) X f R ∂wpProbability G g n) =
      huangSimpleIntegral G g n f := by
  have hneq : g ≠ 0 := by omega
  simpa only [ite_eq_right hneq, huangSimpleIntegral, repetitionSeries, repetitionTerm] using
    actual_original_simple_orbital_integral_all_stable T MI hst h11 h20 f R B hf

open scoped Classical in
include MI in
theorem actual_original_simple_orbital_integral_J14 (hg : 3 ≤ g)
    (f : ℝ → ℝ) (R B : ℝ) (hf : HuangTest f R B) :
    Integrable (fun X => originalSimpleOrbital H (g := g) (n := n) X f R) (wpProbability G g n) ∧
    (∫ X, originalSimpleOrbital H (g := g) (n := n) X f R ∂wpProbability G g n) =
      huangSimpleIntegral G g n f := by
  have h11 : (g, n) ≠ (1, 1) := fun h => by
    have : g = 1 := congrArg Prod.fst h
    omega
  have h20 : (g, n) ≠ (2, 0) := fun h => by
    have : g = 2 := congrArg Prod.fst h
    omega
  exact actual_original_simple_orbital_integral_J14_stable T MI
    (by omega) (by unfold Stable; omega) h11 h20 f R B hf

end WP.V5.Spectral.SimpleOneEdge
