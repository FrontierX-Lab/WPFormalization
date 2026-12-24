import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarOrbits.Occurrence
import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarRecognition.Source
import Papers.WP.Proof.RandomGeometry.V5Dense.ActualMomentCriticalBounds
import Papers.WP.Proof.RandomGeometry.V5Dense.DensePhysicalWaist

/-! For the nested-pair bound in (Q.6), both physical lengths meet the
retained-waist threshold and the original short-waist cutoff. -/

noncomputable section

set_option autoImplicit false

universe u v w z

namespace WP.V5.Stage1.NestedPlanarOrbits

open WP.Critical WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.Stage1.NestedPlanar
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading MeasureTheory Set Filter
open WP.V5.DenseM2 WP.V5.DensePositiveMoments WP.V5.DenseCapCount WP.V5.DenseScales
open scoped ENNReal Topology

/-- The outer waist encloses the middle and innermost cusp sets. The inner
waist encloses just the innermost cusps. -/
def retainedPairWindows (τ δ : ℝ) (a b : ℕ) : Fin 2 → Set ℝ :=
  ![Icc 0 (min δ (physicalP * τ * ((a : ℝ) + (b : ℝ) - 1))),
    Icc 0 (min δ (physicalP * τ * ((b : ℝ) - 1)))]

lemma retained_pair_windows_measurable (τ δ : ℝ) (a b : ℕ) :
    ∀ i, MeasurableSet (retainedPairWindows τ δ a b i) := by
  intro i
  fin_cases i <;> exact measurableSet_Icc

lemma retained_pair_windows_subset (τ δ : ℝ) (a b : ℕ) :
    ∀ i, retainedPairWindows τ δ a b i ⊆ Icc (0 : ℝ) δ := by
  intro i x hx
  fin_cases i <;> exact ⟨hx.1, hx.2.trans (min_le_left _ _)⟩

/-- The physical length/twist integration contains two factors of the
retained scale squared. The volume envelope is taken on the original
isotropic bound δ before this enlargement of the length integrals. -/
lemma retained_pair_window_weight_upper (τ δ : ℝ) (a b : ℕ)
    (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hb : 2 ≤ b) :
    pantsWindowWeight 2 (retainedPairWindows τ δ a b) ≤
      (physicalP * τ) ^ 4 / 4 *
        (((a : ℝ) + (b : ℝ) - 1) ^ 2 * ((b : ℝ) - 1) ^ 2) := by
  have hp : 0 ≤ physicalP := by unfold physicalP; positivity
  have hb' : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hinner : 0 ≤ physicalP * τ * ((b : ℝ) - 1) :=
    mul_nonneg (mul_nonneg hp hτ) (by linarith)
  have houter : 0 ≤ physicalP * τ * ((a : ℝ) + (b : ℝ) - 1) :=
    mul_nonneg (mul_nonneg hp hτ) (by linarith [Nat.cast_nonneg (α := ℝ) a])
  rw [pants_window_weight_eq_product, Fin.prod_univ_two]
  change (∫ s in Icc 0 (min δ (physicalP * τ * ((a : ℝ) + (b : ℝ) - 1))), s) *
    (∫ t in Icc 0 (min δ (physicalP * τ * ((b : ℝ) - 1))), t) ≤ _
  rw [physical_length_integral _ (le_min hδ houter),
    physical_length_integral _ (le_min hδ hinner)]
  calc
    _ ≤ ((physicalP * τ * ((a : ℝ) + (b : ℝ) - 1)) ^ 2 / 2) *
        ((physicalP * τ * ((b : ℝ) - 1)) ^ 2 / 2) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (le_min hδ houter) (min_le_right _ _) 2) (by norm_num)
      · exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (le_min hδ hinner) (min_le_right _ _) 2) (by norm_num)
    _ = _ := by ring

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)
    {g n : ℕ}

/-- The count on the original WP space, with both cut periods below their
respective eligibility bound. -/
def retainedPairStatistic (a b : ℕ) (τ δ : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  subsetStatistic T pathSkeleton planarVertices (fun _ => 0)
    (rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (cuspNumbers n a b))
    (pantsWindowTest (retainedPairWindows τ δ a b)) X

lemma retained_pair_statistic_measurable (MI : MirzakhaniIntegration G H T)
    (a b : ℕ) (τ δ : ℝ) :
    Measurable (retainedPairStatistic T (g := g) (n := n) a b τ δ) :=
  subsetStatistic_measurable T _ _ _ _ MI _
    (pantsWindowTest_measurable _ (retained_pair_windows_measurable τ δ a b))

/-- The original type-wise WP moment with the physical fourth power
`τ^4`, before summing over the middle and innermost cusp allocations. -/
theorem actual_retained_pair_type_mean_upper (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (a b : ℕ) (hb : 2 ≤ b) (hab : a + b ≤ n)
    (τ δ : ℝ) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) :
    (∫⁻ X, retainedPairStatistic T (g := g) (n := n) a b τ δ X ∂wpProbability G g n) ≤
      ENNReal.ofReal (Real.exp (2 * δ) * nestedPlanarPrefactor P g n a b *
        ((physicalP * τ) ^ 4 / 4 *
          (((a : ℝ) + (b : ℝ) - 1) ^ 2 * ((b : ℝ) - 1) ^ 2))) := by
  apply (actual_nested_path_window_mean_upper T MI hg hn a b hab (retainedPairWindows τ δ a b)
    (retained_pair_windows_measurable τ δ a b) δ
    (retained_pair_windows_subset τ δ a b)).trans
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (retained_pair_window_weight_upper τ δ a b hτ hδ hb)
    (mul_nonneg (Real.exp_pos _).le (nested_prefactor_nonneg P g n a b hn)))

/-- Sum over all feasible labelled cusp allocations of the three-component
path. Both windows are used for every type. -/
def allRetainedPairStatistic (τ δ : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ j : Fin n, ∑ k : Fin n,
    if j.val + 1 + (k.val + 2) ≤ n then
      retainedPairStatistic T (j.val + 1) (k.val + 2) τ δ X
    else 0

lemma all_retained_pair_statistic_measurable (MI : MirzakhaniIntegration G H T)
    (τ δ : ℝ) :
    Measurable (allRetainedPairStatistic T (g := g) (n := n) τ δ) := by
  unfold allRetainedPairStatistic
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro k _
  split_ifs
  · exact retained_pair_statistic_measurable T MI _ _ τ δ
  · exact measurable_const

/-- The finite weighted sum that remains after the physical four-length
factor and the volume envelope have been extracted. -/
def retainedPairPrefactorSum (P : PsiTheory) (g n : ℕ) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n,
    if j.val + 1 + (k.val + 2) ≤ n then
      nestedPlanarPrefactor P g n (j.val + 1) (k.val + 2) *
        (((j.val : ℝ) + (k.val : ℝ) + 2) ^ 2 * ((k.val : ℝ) + 1) ^ 2)
    else 0

/-- The all-type WP count bound before the scalar cusp-moment estimate. -/
theorem actual_all_retained_pair_mean_upper (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (τ δ : ℝ) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) :
    (∫⁻ X, allRetainedPairStatistic T (g := g) (n := n) τ δ X ∂wpProbability G g n) ≤
      ENNReal.ofReal (Real.exp (2 * δ) * ((physicalP * τ) ^ 4 / 4) *
        retainedPairPrefactorSum P g n) := by
  let f (j k : Fin n) (X : G.Moduli g n (fun _ => 0)) :=
    if j.val + 1 + (k.val + 2) ≤ n then
      retainedPairStatistic T (j.val + 1) (k.val + 2) τ δ X
    else 0
  let v (j k : Fin n) : ℝ :=
    if j.val + 1 + (k.val + 2) ≤ n then
      nestedPlanarPrefactor P g n (j.val + 1) (k.val + 2) *
        (((j.val : ℝ) + (k.val : ℝ) + 2) ^ 2 * ((k.val : ℝ) + 1) ^ 2)
    else 0
  let B : ℝ := Real.exp (2 * δ) * ((physicalP * τ) ^ 4 / 4)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hv (j k : Fin n) : 0 ≤ v j k := by
    dsimp only [v]
    split_ifs
    · exact mul_nonneg (nested_prefactor_nonneg P g n _ _ hn) (by positivity)
    · exact le_rfl
  have hm (j k : Fin n) : Measurable (f j k) := by
    dsimp only [f]
    split_ifs
    · exact retained_pair_statistic_measurable T MI _ _ τ δ
    · exact measurable_const
  have hi (j k : Fin n) :
      (∫⁻ X, f j k X ∂wpProbability G g n) ≤ ENNReal.ofReal (B * v j k) := by
    dsimp only [f, v]
    split_ifs with hab
    · have hb := actual_retained_pair_type_mean_upper T MI hg hn (j.val + 1) (k.val + 2)
        (by omega) hab τ δ hτ hδ
      refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
      dsimp only [B]
      push_cast
      ring
    · simp
  change (∫⁻ X, (∑ j : Fin n, ∑ k : Fin n, f j k X) ∂wpProbability G g n) ≤ _
  rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun k _ => hm j k))]
  simp_rw [lintegral_finsetSum _ (fun k _ => hm _ k)]
  calc
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, ENNReal.ofReal (B * v j k) :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hi j k))
    _ = ENNReal.ofReal (∑ j : Fin n, ∑ k : Fin n, B * v j k) := by
      rw [ENNReal.ofReal_sum_of_nonneg
        (fun j _ => Finset.sum_nonneg (fun k _ => mul_nonneg hB (hv j k)))]
      apply Finset.sum_congr rfl
      intro j _
      exact (ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg hB (hv j k))).symm
    _ = _ := by
      congr 1
      simp_rw [← Finset.mul_sum]
      rfl

/-- Finite sum of a fixed planar area moment over the types used by the
three-piece path. -/
def retainedTypeMoment (P : PsiTheory) (x : ℝ) (N p : ℕ) : ℝ :=
  ∑ j : Fin N, ((j.val : ℝ) + 1) ^ p * generalPlanarTypeWeight P (j.val + 2) x

/-- The two retained physical length factors leave a product of the third
middle and second inner area moments, and a product of the first middle
and fourth inner area moments. -/
theorem retained_pair_prefactor_sum_upper (P : PsiTheory) :
    ∃ A : ℝ, 0 < A ∧ ∀ g n : ℕ, 2 ≤ g →
      A ≤ min (2 * (g : ℝ) - 1) ((n - 1 : ℕ) : ℝ) →
      let x := primitiveSaddleX g n
      let M := retainedTypeMoment P x n
      retainedPairPrefactorSum P g n ≤
        (3 * (n : ℝ) * x ^ 2 / physicalP ^ 2) * (M 3 * M 2 + M 1 * M 4) := by
  obtain ⟨A, hA, hbound⟩ := actual_nested_prefactor_upper P
  refine ⟨A, hA, ?_⟩
  intro g n hg hsize
  let x := primitiveSaddleX g n
  let F : ℝ := 3 * (n : ℝ) * x ^ 2 / (4 * physicalP ^ 2)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hx := (primitive_saddle_mem_closed g n (by omega)).1
  let w (j : Fin n) := generalPlanarTypeWeight P (j.val + 2) x
  let m (j : Fin n) : ℝ := (j.val : ℝ) + 1
  have hw (j : Fin n) : 0 ≤ w j := general_planar_type_weight_nonneg P _ _ hx
  have hm (j : Fin n) : 1 ≤ m j :=
    le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j.val)
  have hm0 (j : Fin n) : 0 ≤ m j := (by norm_num : (0 : ℝ) ≤ 1).trans (hm j)
  have hcoef : 4 * F = 3 * (n : ℝ) * x ^ 2 / physicalP ^ 2 := by
    dsimp only [F]
    ring
  change retainedPairPrefactorSum P g n ≤
    (3 * (n : ℝ) * x ^ 2 / physicalP ^ 2) *
      (retainedTypeMoment P x n 3 * retainedTypeMoment P x n 2 +
        retainedTypeMoment P x n 1 * retainedTypeMoment P x n 4)
  rw [← hcoef]
  calc
    _ ≤ ∑ j : Fin n, ∑ k : Fin n,
        4 * F * ((m j ^ 3 * w j) * (m k ^ 2 * w k) + (m j ^ 1 * w j) * (m k ^ 4 * w k)) := by
      unfold retainedPairPrefactorSum
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      split_ifs with hab
      · have h := hbound g n hg hsize (j.val + 1) (k.val + 2) (by omega) (by omega) hab
        have hpref : nestedPlanarPrefactor P g n (j.val + 1) (k.val + 2) ≤
            F * (m j + 1) * w j * w k := by
          simpa only [F, m, w, x, Nat.cast_add, Nat.cast_one, Nat.add_assoc] using h
        have hp : (m j + m k) ^ 2 ≤ 2 * m j ^ 2 + 2 * m k ^ 2 := by
          nlinarith only [sq_nonneg (m j - m k)]
        have hpoly : (m j + 1) * ((m j + m k) ^ 2 * m k ^ 2) ≤
            4 * (m j ^ 3 * m k ^ 2 + m j ^ 1 * m k ^ 4) := by
          calc
            _ ≤ (2 * m j) * ((2 * m j ^ 2 + 2 * m k ^ 2) * m k ^ 2) := by
              exact mul_le_mul (by linarith [hm j])
                (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) (by positivity)
                (mul_nonneg (by norm_num) (hm0 j))
            _ = _ := by ring
        calc
          _ = nestedPlanarPrefactor P g n (j.val + 1) (k.val + 2) *
                ((m j + m k) ^ 2 * m k ^ 2) := by dsimp [m]; ring
          _ ≤ (F * (m j + 1) * w j * w k) * ((m j + m k) ^ 2 * m k ^ 2) :=
            mul_le_mul_of_nonneg_right hpref (by positivity)
          _ = (F * w j * w k) * ((m j + 1) * ((m j + m k) ^ 2 * m k ^ 2)) := by ring
          _ ≤ (F * w j * w k) * (4 * (m j ^ 3 * m k ^ 2 + m j ^ 1 * m k ^ 4)) :=
            mul_le_mul_of_nonneg_left hpoly (mul_nonneg (mul_nonneg hF (hw j)) (hw k))
          _ = _ := by ring
      · exact mul_nonneg (mul_nonneg (by norm_num) hF)
          (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hm0 j) _) (hw j))
            (mul_nonneg (pow_nonneg (hm0 k) _) (hw k)))
            (mul_nonneg (mul_nonneg (pow_nonneg (hm0 j) _) (hw j))
              (mul_nonneg (pow_nonneg (hm0 k) _) (hw k))))
    _ = _ := by
      have hprod (p q : ℕ) :
          (∑ j : Fin n, ∑ k : Fin n, (m j ^ p * w j) * (m k ^ q * w k)) =
            retainedTypeMoment P x n p * retainedTypeMoment P x n q := by
        unfold retainedTypeMoment
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
      rw [← hprod 3 2, ← hprod 1 4, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]

/-- A Borel event defined by the actual WP count used for the nested-pair
estimate. -/
def retainedPairEvent (τ δ : ℝ) : Set (G.Moduli g n (fun _ => 0)) :=
  {X | 1 ≤ allRetainedPairStatistic T τ δ X}

lemma retained_pair_event_measurable (MI : MirzakhaniIntegration G H T) (τ δ : ℝ) :
    MeasurableSet (retainedPairEvent T (g := g) (n := n) τ δ) :=
  measurableSet_le measurable_const (all_retained_pair_statistic_measurable T MI τ δ)

/-- Markov's inequality for the finite, simultaneous two-waist windows. -/
theorem actual_retained_pair_probability_upper (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (τ δ : ℝ) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) :
    wpProbability G g n (retainedPairEvent T τ δ) ≤
      ENNReal.ofReal (Real.exp (2 * δ) * ((physicalP * τ) ^ 4 / 4) *
        retainedPairPrefactorSum P g n) := by
  have hm := meas_ge_le_lintegral_div (μ := wpProbability G g n)
    (all_retained_pair_statistic_measurable T MI τ δ).aemeasurable
    (by norm_num : (1 : ℝ≥0∞) ≠ 0) (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
  have h : wpProbability G g n (retainedPairEvent T τ δ) ≤
      ∫⁻ X, allRetainedPairStatistic T τ δ X ∂wpProbability G g n := by
    simpa only [retainedPairEvent, div_one] using hm
  exact h.trans (actual_all_retained_pair_mean_upper T MI hg hn τ δ hτ hδ)

lemma retained_pair_statistic_le_all (a b : ℕ) (ha : 1 ≤ a) (hb : 2 ≤ b) (hab : a + b ≤ n)
    (τ δ : ℝ) (X : G.Moduli g n (fun _ => 0)) :
    retainedPairStatistic T a b τ δ X ≤ allRetainedPairStatistic T τ δ X := by
  let j : Fin n := ⟨a - 1, by omega⟩
  let k : Fin n := ⟨b - 2, by omega⟩
  have hja : j.val + 1 = a := by dsimp [j]; omega
  have hkb : k.val + 2 = b := by dsimp [k]; omega
  have hj := Finset.single_le_sum
    (f := fun i : Fin n => if j.val + 1 + (i.val + 2) ≤ n then
      retainedPairStatistic T (j.val + 1) (i.val + 2) τ δ X else 0)
    (fun _ _ => zero_le) (Finset.mem_univ k)
  have hk := Finset.single_le_sum
    (f := fun l : Fin n => ∑ i : Fin n, if l.val + 1 + (i.val + 2) ≤ n then
      retainedPairStatistic T (l.val + 1) (i.val + 2) τ δ X else 0)
    (fun _ _ => zero_le) (Finset.mem_univ j)
  simpa only [hja, hkb, ite_eq_left hab, allRetainedPairStatistic] using hj.trans hk

/-- View an eligible ordered pair as a distinct summand of the original
WP path statistic, with its own cusp allocation and orbit witness. -/
theorem actual_eligible_nested_pair_window_witness (C : CollarGeometry G H T)
    (hg : 17 ≤ g) (X : G.Moduli g n (fun _ => 0)) (outer inner : H.Primitive g n X)
    (S₀ S₁ : Finset (Fin n)) (hs₀ : H.planarSide outer = some S₀)
    (hs₁ : H.planarSide inner = some S₁) (hproper : S₁ ⊂ S₀)
    (τ δ : ℝ) (hδ : δ < 2 * Real.arsinh 1)
    (hL₀ : H.length outer ≤ δ) (hL₁ : H.length inner ≤ δ)
    (hτ₀ : H.length outer ≤ physicalP * τ * ((S₀.card : ℝ) - 1))
    (hτ₁ : H.length inner ≤ physicalP * τ * ((S₁.card : ℝ) - 1)) :
    ∃ (a b : ℕ) (p : RootedOrbits T pathSkeleton planarVertices (fun _ => 0)),
      1 ≤ a ∧ 2 ≤ b ∧ a + b ≤ n ∧
      p ∈ rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (cuspNumbers n a b) ∧
      T.orbitMem p.val X (![outer, inner]) ∧
      ∀ i, H.length ((![outer, inner] : Fin 2 → H.Primitive g n X) i) ∈
        retainedPairWindows τ δ a b i := by
  have hne : outer ≠ inner := by
    intro h
    rw [h, hs₁] at hs₀
    exact (ne_of_lt hproper) (Option.some.inj hs₀)
  let γ : Fin 2 → H.Primitive g n X := ![outer, inner]
  have hi : Function.Injective γ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [γ]
  have hs : ∀ i, H.simple (γ i) := by
    intro i
    fin_cases i
    · exact H.planar_simple outer S₀ hs₀
    · exact H.planar_simple inner S₁ hs₁
  have hL : ∀ i, H.length (γ i) ≤ δ := by
    intro i
    fin_cases i
    · exact hL₀
    · exact hL₁
  have hd : ∀ i j, i ≠ j → T.disjoint (γ i) (γ j) := by
    intro i j hij
    exact C.shortSimple_disjoint _ _ (hi.ne hij) (hs i) (hs j)
      ((hL i).trans_lt hδ) ((hL j).trans_lt hδ)
  obtain ⟨o, ho, _⟩ := T.orbit_partition X γ hi hs hd
  have hp₀ : (T.cut o).PlanarSide 0 S₀ :=
    (T.planarSide_iff o X γ ho (by omega) 0 S₀).mp hs₀
  have hp₁ : (T.cut o).PlanarSide 1 S₁ :=
    (T.planarSide_iff o X γ ho (by omega) 1 S₁).mp hs₁
  have hc₁ : 2 ≤ S₁.card := H.planar_stable inner S₁ hs₁
  have hSn : S₁.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨F, hroot, hinner, houter⟩ := NestedPlanarRecognition.nested_planar_cut_realization
    (T.cut o) (by omega) (T.cut_connected o) (T.cut_euler o) S₀ S₁ hp₀ hp₁ hproper hSn
  let a := cutCuspHistogram F.cusps 1
  let b := cutCuspHistogram F.cusps 2
  let p : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) := ⟨o, F, hroot⟩
  have hp : p ∈ rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (cuspNumbers n a b) :=
    realized_path_class_membership T hg o F hroot
  obtain ⟨ha, hb, hab⟩ := realized_path_cusp_ranges T o F hroot
  have houter' : (a : ℝ) + (b : ℝ) = (S₀.card : ℝ) := by exact_mod_cast houter
  have hinner' : b = S₁.card := hinner
  have htest : ∀ i, H.length (γ i) ∈ retainedPairWindows τ δ a b i := by
    intro i
    fin_cases i
    · change H.length outer ∈ Icc 0 (min δ (physicalP * τ * ((a : ℝ) + (b : ℝ) - 1)))
      exact ⟨(H.length_pos _).le, le_min hL₀ (by simpa only [houter'] using hτ₀)⟩
    · change H.length inner ∈ Icc 0 (min δ (physicalP * τ * ((b : ℝ) - 1)))
      exact ⟨(H.length_pos _).le, le_min hL₁ (by simpa only [hinner'] using hτ₁)⟩
  exact ⟨a, b, p, ha, hb, hab, hp, ho, htest⟩

/-- Both physical thresholds on nested planar sides imply occurrence in
the same measurable two-waist event. The path and its cusp-class witness
are recovered from the two original curves. -/
theorem actual_eligible_nested_pair_mem_retained_event (C : CollarGeometry G H T)
    (hg : 17 ≤ g) (X : G.Moduli g n (fun _ => 0)) (outer inner : H.Primitive g n X)
    (S₀ S₁ : Finset (Fin n)) (hs₀ : H.planarSide outer = some S₀)
    (hs₁ : H.planarSide inner = some S₁) (hproper : S₁ ⊂ S₀)
    (τ δ : ℝ) (hδ : δ < 2 * Real.arsinh 1)
    (hL₀ : H.length outer ≤ δ) (hL₁ : H.length inner ≤ δ)
    (hτ₀ : H.length outer ≤ physicalP * τ * ((S₀.card : ℝ) - 1))
    (hτ₁ : H.length inner ≤ physicalP * τ * ((S₁.card : ℝ) - 1)) :
    X ∈ retainedPairEvent T τ δ := by
  obtain ⟨a, b, p, ha, hb, hab, hp, ho, htest⟩ :=
    actual_eligible_nested_pair_window_witness T C hg X outer inner S₀ S₁
      hs₀ hs₁ hproper τ δ hδ hL₀ hL₁ hτ₀ hτ₁
  unfold retainedPairEvent
  exact (actual_pair_one_le_path_window T a b X p hp (![outer, inner]) ho _ htest).trans
    (retained_pair_statistic_le_all T a b ha hb hab τ δ X)

/-- The middle cusp sum with one extra mark stays bounded at the
planar critical point. It is controlled by the actual second derivative
of the genus-zero volume series. -/
theorem retained_type_moment_one_bound (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝[<] xCritical, ∀ N : ℕ,
      retainedTypeMoment P x N 1 ≤ C := by
  have hxc : 0 < xCritical := Analysis.critical_x_pos
  have hxlo : ∀ᶠ x in 𝓝[<] xCritical, xCritical / 2 < x :=
    (eventually_gt_nhds (show xCritical / 2 < xCritical by linarith)).filter_mono
      nhdsWithin_le_nhds
  have hlim := (planar_second_tendsto_critical P).eventually_lt_const
    (show y₀ < y₀ + 1 by linarith)
  have hy : 0 < y₀ + 1 := by linarith [WP.y₀_pos]
  refine ⟨4 * (y₀ + 1) / xCritical, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hxlo, hlim] with x hx hxl hmarked
  intro N
  have hxpos : 0 < x := by linarith
  have hs₀ := (planar_marked_shift_hasSum P 2 1 x ⟨hxpos, hx⟩ (by
    intro j hj
    have he : j = 0 := by omega
    rw [he]
    exact planar_second_zero P)).mul_left 2
  have hs : HasSum
      (fun j : ℕ => ((j : ℝ) + 2) * generalPlanarTypeWeight P (j + 2) x)
      (2 * markedF P 0 2 x / x) := by
    rw [pow_one, ← mul_div_assoc] at hs₀
    convert hs₀ using 1
    funext j
    have hw : 2 * realCoeff (iteratedDeriv 1 (Phi P 0)) (j + 2) =
        2 * primitivePlanarWeight P (j + 2) := by
      simpa only [general_planar_type_weight_add_two, one_pow, mul_one] using
        (general_planar_type_coefficient P (j + 2))
    rw [show (2 : ℕ) = 1 + 1 by rfl, realCoeff_iterated_succ P 0 1 (j + 1),
      general_planar_type_weight_add_two]
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_assoc] at *
    linarith only [congrArg (fun t : ℝ => (((j : ℝ) + 1 + 1) * x ^ j) * t) hw]
  calc
    retainedTypeMoment P x N 1 ≤
        ∑ j : Fin N, ((j.val : ℝ) + 2) * generalPlanarTypeWeight P (j.val + 2) x := by
      unfold retainedTypeMoment
      apply Finset.sum_le_sum
      intro j _
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (general_planar_type_weight_nonneg P _ _ hxpos.le)
    _ ≤ 2 * markedF P 0 2 x / x := by
      rw [← hs.tsum_eq, Fin.sum_univ_eq_sum_range
        (fun j : ℕ => ((j : ℝ) + 2) * generalPlanarTypeWeight P (j + 2) x)]
      exact hs.summable.sum_le_tsum _ (fun j _ => mul_nonneg (by positivity)
        (general_planar_type_weight_nonneg P _ _ hxpos.le))
    _ ≤ 2 * (y₀ + 1) / (xCritical / 2) := by
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmarked.le (by norm_num))
        hxpos.le).trans
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hxl.le
    _ = _ := by ring

lemma retained_type_moment_le_areaMoment (P : PsiTheory) (x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) (N p : ℕ) (hp : 2 ≤ p) :
    retainedTypeMoment P x N p ≤ areaMoment P (p : ℝ) x := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hs := (actual_moment_radius_comparison P (p : ℝ) hp' p hp (by linarith)
    x hx).1
  simp only [Real.rpow_eq_pow, Real.rpow_natCast] at hs
  unfold retainedTypeMoment areaMoment
  simp only [Real.rpow_eq_pow, Real.rpow_natCast]
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ => ((j : ℝ) + 1) ^ p * generalPlanarTypeWeight P (j + 2) x)]
  exact hs.sum_le_tsum _ (fun j _ => mul_nonneg (by positivity)
    (general_planar_type_weight_nonneg P _ _ hx.1))

/-- The full all-type cusp sum of the two retained waists has the
paper's critical exponent `ε^(-5/2)`. -/
theorem retained_pair_prefactor_sum_dense_uniform (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ, DenseGrowth n → ∀ᶠ g in atTop,
      retainedPairPrefactorSum P g (n g) ≤
        C * (n g : ℝ) * (denseEpsilon g (n g)) ^ (-(5 / 2) : ℝ) := by
  obtain ⟨A, hA, hsum⟩ := retained_pair_prefactor_sum_upper P
  obtain ⟨C₁, hC₁, h₁⟩ := retained_type_moment_one_bound P
  obtain ⟨C₂, hC₂, h₂⟩ := actual_moment_critical_bound P 2 (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := actual_moment_critical_bound P 3 (by norm_num)
  obtain ⟨C₄, hC₄, h₄⟩ := actual_moment_critical_bound P 4 (by norm_num)
  let B : ℝ := 3 * xCritical ^ 2 / physicalP ^ 2
  have hxC := Analysis.critical_x_pos
  have hB : 0 < B := by dsimp [B, physicalP]; positivity
  refine ⟨B * (C₃ * C₂ + C₁ * C₄), by positivity, ?_⟩
  intro n hn
  have ht := DenseShifts.dense_saddle_tendsto_left n hn
  have hninf : Tendsto n atTop atTop := DenseShifts.dense_cusps_tendsto n hn
  filter_upwards [eventually_ge_atTop 2, primitive_planar_size_eventually n hninf A,
    ht.eventually self_mem_nhdsWithin,
    ht.eventually (eventually_gt_nhds hxC |>.filter_mono nhdsWithin_le_nhds),
    ht.eventually h₁, ht.eventually h₂, ht.eventually h₃, ht.eventually h₄] with
    g hg hsize hxlt hx0 hm₁ hm₂ hm₃ hm₄
  let x := primitiveSaddleX g (n g)
  let e := denseEpsilon g (n g)
  let M := retainedTypeMoment P x (n g)
  have hx : x ∈ Ico (0 : ℝ) xCritical := ⟨hx0.le, hxlt⟩
  have he : 0 < e := sub_pos.mpr ((div_lt_one hxC).mpr hxlt)
  have he₁ : e ≤ 1 := sub_le_self _ (div_nonneg hx.1 hxC.le)
  have hm (p : ℕ) : 0 ≤ M p :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (by positivity)
      (general_planar_type_weight_nonneg P _ _ hx.1))
  have h2 : M 2 ≤ C₂ * e ^ (-(1 / 2) : ℝ) := by
    apply (retained_type_moment_le_areaMoment P x hx _ 2 (by norm_num)).trans
    convert hm₂ using 1; norm_num [e, denseEpsilon]
  have h3 : M 3 ≤ C₃ * e ^ (-(3 / 2) : ℝ) := by
    apply (retained_type_moment_le_areaMoment P x hx _ 3 (by norm_num)).trans
    convert hm₃ using 1; norm_num [e, denseEpsilon]
  have h4 : M 4 ≤ C₄ * e ^ (-(5 / 2) : ℝ) := by
    apply (retained_type_moment_le_areaMoment P x hx _ 4 (by norm_num)).trans
    convert hm₄ using 1; norm_num [e, denseEpsilon]
  have hmul : e ^ (-(3 / 2) : ℝ) * e ^ (-(1 / 2) : ℝ) ≤ e ^ (-(5 / 2) : ℝ) := by
    rw [← Real.rpow_add he]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have hprod : M 3 * M 2 + M 1 * M 4 ≤
      (C₃ * C₂ + C₁ * C₄) * e ^ (-(5 / 2) : ℝ) := by
    have h32 := mul_le_mul h3 h2 (hm 2) (by positivity)
    have h14 := mul_le_mul (hm₁ (n g)) h4 (hm 4) hC₁.le
    calc
      _ ≤ (C₃ * e ^ (-(3 / 2) : ℝ)) * (C₂ * e ^ (-(1 / 2) : ℝ)) +
          C₁ * (C₄ * e ^ (-(5 / 2) : ℝ)) := add_le_add h32 h14
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hmul (mul_nonneg hC₃.le hC₂.le)]
  have hcoef : 3 * (n g : ℝ) * x ^ 2 / physicalP ^ 2 ≤ B * (n g : ℝ) := by
    calc
      _ ≤ 3 * (n g : ℝ) * xCritical ^ 2 / physicalP ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2.le 2) (by positivity))
          (sq_nonneg _)
      _ = _ := by dsimp [B]; ring
  exact (hsum g (n g) hg hsize).trans
    ((mul_le_mul hcoef hprod (add_nonneg (mul_nonneg (hm 3) (hm 2)) (mul_nonneg (hm 1) (hm 4)))
      (mul_nonneg hB.le (Nat.cast_nonneg _))).trans_eq (by ring))

theorem retained_pair_prefactor_sum_dense_bound (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      retainedPairPrefactorSum P g (n g) ≤
        C * (n g : ℝ) * (denseEpsilon g (n g)) ^ (-(5 / 2) : ℝ) := by
  obtain ⟨C, hC, h⟩ := retained_pair_prefactor_sum_dense_uniform P
  exact ⟨C, hC, h n hn⟩

lemma dense_retained_pair_scale_bounds_uniform (P : PsiTheory) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ → ℕ, DenseGrowth n → ∀ᶠ g in atTop,
      0 < denseEpsilon g (n g) ∧ denseEpsilon g (n g) ≤ 1 ∧ 0 < denseS P g (n g) ∧
        c * (n g : ℝ) ≤ Real.sqrt (denseEpsilon g (n g)) * denseS P g (n g) ^ 2 ∧
        Real.sqrt (denseEpsilon g (n g)) * denseS P g (n g) ^ 2 ≤ C * (n g : ℝ) := by
  let D : ℝ := xCritical / (4 * physicalP) * Real.sqrt (2 / (Analysis.criticalB * xCritical))
  have hxC : 0 < xCritical := Analysis.critical_x_pos
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hD : 0 < D := mul_pos (by positivity) (Real.sqrt_pos.mpr
    (div_pos (by norm_num) (mul_pos Analysis.criticalB_pos hxC)))
  refine ⟨D / 2, 2 * D, by positivity, by positivity, ?_⟩
  intro n hn
  have hlim := actual_squaredS_moment_scale P n hn
  have hlow := hlim.eventually (eventually_gt_nhds (show D / 2 < D by linarith))
  have hhigh := hlim.eventually (eventually_lt_nhds (show D < 2 * D by linarith))
  have hninf := DenseShifts.dense_cusps_tendsto n hn
  filter_upwards [hninf.eventually_ge_atTop 2, eventually_ge_atTop 1, hlow, hhigh] with
    g hng hg hlo hhi
  have hnr : 0 < (n g : ℝ) := by exact_mod_cast (show 0 < n g by omega)
  have hpos := dense_parameters_positive P g (n g) hg hng
  have he₁ : denseEpsilon g (n g) ≤ 1 := sub_le_self _ (div_nonneg hpos.1.1.le hxC.le)
  refine ⟨hpos.2.1, he₁, hpos.2.2.2.2, ?_, ?_⟩
  · rw [mul_comm (Real.sqrt _)]
    exact ((lt_div_iff₀ hnr).mp hlo).le
  · rw [mul_comm (Real.sqrt _)]
    exact ((div_lt_iff₀ hnr).mp hhi).le

lemma dense_retained_pair_scale_bounds (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ g in atTop,
      0 < denseEpsilon g (n g) ∧ denseEpsilon g (n g) ≤ 1 ∧ 0 < denseS P g (n g) ∧
        c * (n g : ℝ) ≤ Real.sqrt (denseEpsilon g (n g)) * denseS P g (n g) ^ 2 ∧
        Real.sqrt (denseEpsilon g (n g)) * denseS P g (n g) ^ 2 ≤ C * (n g : ℝ) := by
  obtain ⟨c, C, hc, hC, h⟩ := dense_retained_pair_scale_bounds_uniform P
  exact ⟨c, C, hc, hC, h n hn⟩

private lemma retained_pair_scale_normalization (N S e c R : ℝ)
    (hN : 0 < N) (hS : 0 < S) (he : 0 < e) (hc : 0 < c)
    (hscale : c * N ≤ Real.sqrt e * S ^ 2) :
    N * (R / S) ^ 4 * e ^ (-(5 / 2) : ℝ) ≤
      (c ^ 2)⁻¹ * (N * e ^ (3 / 2 : ℝ))⁻¹ * R ^ 4 := by
  let s := Real.sqrt e
  have hs : 0 < s := Real.sqrt_pos.mpr he
  have hpow (k : ℕ) : e ^ ((1 / 2 : ℝ) * (k : ℝ)) = s ^ k := by
    rw [Real.rpow_mul_natCast he.le, ← Real.sqrt_eq_rpow]
  have h3 : e ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num]
    exact hpow 3
  have h5 : e ^ (-(5 / 2) : ℝ) = (s ^ 5)⁻¹ := by
    rw [Real.rpow_neg he.le]
    congr 1
    rw [show (5 / 2 : ℝ) = (1 / 2 : ℝ) * (5 : ℕ) by norm_num]
    exact hpow 5
  have hE : 0 < s * S ^ 2 := by positivity
  have hratio : N ^ 2 / (s * S ^ 2) ^ 2 ≤ (c ^ 2)⁻¹ := by
    apply (div_le_iff₀ (sq_pos_of_pos hE)).mpr
    calc
      N ^ 2 = (c * N) ^ 2 / c ^ 2 := by field_simp
      _ ≤ (s * S ^ 2) ^ 2 / c ^ 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hscale 2) (sq_nonneg _)
      _ = _ := by ring
  rw [h3, h5]
  calc
    _ = (N ^ 2 / (s * S ^ 2) ^ 2) * ((N * s ^ 3)⁻¹ * R ^ 4) := by
      field_simp [hN.ne', hS.ne', hs.ne']
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hratio (by positivity : 0 ≤ (N * s ^ 3)⁻¹ * R ^ 4)

/-- The original nested-pair majorant has exactly the `η R^4` scale
on the dense WP space, with τ chosen as `R/S`. -/
theorem actual_retained_pair_mean_paper_scale_uniform (MI : MirzakhaniIntegration G H T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ, DenseGrowth n → ∀ᶠ g in atTop, ∀ R δ : ℝ, 0 ≤ R → 0 ≤ δ → δ ≤ 1 →
      (∫⁻ X, allRetainedPairStatistic T (g := g) (n := n g) (R / denseS P g (n g)) δ X
        ∂wpProbability G g (n g)) ≤ ENNReal.ofReal (C * denseEta g (n g) * R ^ 4) := by
  obtain ⟨c, C, hc, _, hscale⟩ := dense_retained_pair_scale_bounds_uniform P
  obtain ⟨B, hB, hbound⟩ := retained_pair_prefactor_sum_dense_uniform P
  have hP : 0 < physicalP := by unfold physicalP; positivity
  let F : ℝ := Real.exp 2 * (physicalP ^ 4 / 4) * B
  refine ⟨F * (c ^ 2)⁻¹, by dsimp [F]; positivity, ?_⟩
  intro n hn
  have hninf := DenseShifts.dense_cusps_tendsto n hn
  filter_upwards [hscale n hn, hbound n hn, eventually_ge_atTop 3, hninf.eventually_ge_atTop 1] with
    g hscale hbound hg hng
  intro R δ hR hδ hδ₁
  obtain ⟨he, _, hS, hSlower, _⟩ := hscale
  let e := denseEpsilon g (n g)
  let S := denseS P g (n g)
  let τ := R / S
  have hτ : 0 ≤ τ := div_nonneg hR hS.le
  have hnpos : 0 < (n g : ℝ) := by exact_mod_cast (show 0 < n g by omega)
  have hnorm := retained_pair_scale_normalization (n g : ℝ) S e c R hnpos hS he hc hSlower
  apply (actual_all_retained_pair_mean_upper T MI hg hng τ δ hτ hδ).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp 2 * ((physicalP * τ) ^ 4 / 4) *
        (B * (n g : ℝ) * e ^ (-(5 / 2) : ℝ)) := by
      apply mul_le_mul _ hbound
        (by
          unfold retainedPairPrefactorSum
          apply Finset.sum_nonneg
          intro j _
          apply Finset.sum_nonneg
          intro k _
          split_ifs
          · exact mul_nonneg (nested_prefactor_nonneg P g (n g) _ _ hng) (by positivity)
          · exact le_rfl)
        (by positivity)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = F * ((n g : ℝ) * τ ^ 4 * e ^ (-(5 / 2) : ℝ)) := by dsimp [F]; ring
    _ ≤ F * ((c ^ 2)⁻¹ * ((n g : ℝ) * e ^ (3 / 2 : ℝ))⁻¹ * R ^ 4) :=
      mul_le_mul_of_nonneg_left hnorm (by dsimp [F]; positivity)
    _ = _ := by simp only [denseEta, Real.rpow_eq_pow, e]; ring

theorem actual_retained_pair_mean_paper_scale (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop, ∀ R δ : ℝ, 0 ≤ R → 0 ≤ δ → δ ≤ 1 →
      (∫⁻ X, allRetainedPairStatistic T (g := g) (n := n g) (R / denseS P g (n g)) δ X
        ∂wpProbability G g (n g)) ≤ ENNReal.ofReal (C * denseEta g (n g) * R ^ 4) := by
  obtain ⟨C, hC, h⟩ := actual_retained_pair_mean_paper_scale_uniform T MI
  exact ⟨C, hC, h n hn⟩

/-- The exact logarithmic scale in (Q.2) makes the (Q.6) nested-pair
error vanish under the paper's persistence condition (18.6). -/
theorem persistence_dense_eta_log_eighth_tendsto_zero (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hw : PersistenceWindow P n) :
    Tendsto (fun g => denseEta g (n g) * Real.log ((n g : ℝ) + 2) ^ 8) atTop (𝓝 0) := by
  obtain ⟨c, C, _, hC, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  have hninf := DenseShifts.dense_cusps_tendsto n hn
  have hcast : Tendsto (fun g : ℕ => (n g : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hninf
  have hlog := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2 : ℝ) hcast)
  have hwin : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ 10 /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0) := hw
  have hupper := (hwin.pow 2).const_mul C
  have hupper' : Tendsto
      (fun g : ℕ => C * (Real.log ((n g : ℝ) + 2) ^ 10 /
        (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using hupper
  apply squeeze_zero' ?_ ?_ hupper'
  · filter_upwards [hscale] with g h
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg h.1.le _))) (by positivity)
  · filter_upwards [hscale, hninf.eventually_ge_atTop 1, hlog.eventually_ge_atTop 1] with
      g hg hng hlogg
    obtain ⟨he, he₁, hS, _, hscaleupper⟩ := hg
    let L := Real.log ((n g : ℝ) + 2)
    let e := denseEpsilon g (n g)
    let s := Real.sqrt e
    let S := denseS P g (n g)
    let N := (n g : ℝ)
    have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n g by omega)
    have hL : 0 < L := lt_of_lt_of_le zero_lt_one hlogg
    have hs : 0 < s := Real.sqrt_pos.mpr he
    have heq : e = s ^ 2 := (Real.sq_sqrt he.le).symm
    have h3 : e ^ (3 / 2 : ℝ) = e * s := by
      calc
        _ = e ^ (1 + 1 / 2 : ℝ) := by congr 1; norm_num
        _ = e ^ (1 : ℝ) * e ^ (1 / 2 : ℝ) := Real.rpow_add he _ _
        _ = _ := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hnrm : denseEta g (n g) * L ^ 8 =
        (L ^ 10 / (e ^ 3 * S)) ^ 2 * (e ^ 4 / L ^ 12) * (S ^ 2 * s / N) := by
      change (N * e ^ (3 / 2 : ℝ))⁻¹ * L ^ 8 = _
      rw [h3, heq]
      have hS0 : S ≠ 0 := hS.ne'
      field_simp [hN.ne', hs.ne', hL.ne', hS0]
    have hmid : e ^ 4 / L ^ 12 ≤ 1 := by
      exact (div_le_one (pow_pos hL 12)).mpr
        ((pow_le_one₀ he.le he₁).trans (one_le_pow₀ hlogg))
    have hlast : S ^ 2 * s / N ≤ C := by
      rw [mul_comm]
      exact (div_le_iff₀ hN).mpr hscaleupper
    rw [hnrm]
    have hz : 0 ≤ S ^ 2 * s / N := by positivity
    calc
      _ = (L ^ 10 / (e ^ 3 * S)) ^ 2 * ((e ^ 4 / L ^ 12) * (S ^ 2 * s / N)) := by ring
      _ ≤ (L ^ 10 / (e ^ 3 * S)) ^ 2 * (1 * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hmid hlast hz (by norm_num)) (sq_nonneg _)
      _ = _ := by dsimp [L, e, S]; ring

/-- Probability of the genuine WP event that contains every nested pair
satisfying both physical retention thresholds tends to zero under
    the corresponding overlap-scale limit. -/
theorem actual_dense_retained_pair_probability_tendsto_zero_of_limit
    (MI : MirzakhaniIntegration G H T) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hlimit : Tendsto (fun g : ℕ => denseEta g (n g) * Real.log ((n g : ℝ) + 2) ^ 8)
      atTop (𝓝 0)) :
    Tendsto (fun g =>
      let L := Real.log ((n g : ℝ) + 2)
      wpProbability G g (n g) (retainedPairEvent T (L ^ 2 / denseS P g (n g)) L⁻¹))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hmean⟩ := actual_retained_pair_mean_paper_scale T MI n hn
  have hz := hlimit.const_mul C
  rw [mul_zero] at hz
  have hu : Tendsto (fun g => ENNReal.ofReal
      (C * (denseEta g (n g) * Real.log ((n g : ℝ) + 2) ^ 8))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _ => zero_le))
  have hninf := DenseShifts.dense_cusps_tendsto n hn
  have hcast : Tendsto (fun g : ℕ => (n g : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hninf
  have hlog := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2 : ℝ) hcast)
  filter_upwards [hmean, hlog.eventually_ge_atTop 1] with g hm hLg
  let L := Real.log ((n g : ℝ) + 2)
  let τ := L ^ 2 / denseS P g (n g)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hLg
  have hm := hm (L ^ 2) L⁻¹ (sq_nonneg _) (inv_nonneg.mpr hL.le) (inv_le_one_of_one_le₀ hLg)
  have hmarkov := meas_ge_le_lintegral_div (μ := wpProbability G g (n g))
    (all_retained_pair_statistic_measurable T MI τ L⁻¹).aemeasurable
    (by norm_num : (1 : ℝ≥0∞) ≠ 0) (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
  change wpProbability G g (n g) (retainedPairEvent T τ L⁻¹) ≤
    ENNReal.ofReal (C * (denseEta g (n g) * L ^ 8))
  apply (by simpa only [retainedPairEvent, div_one] using hmarkov :
    wpProbability G g (n g) (retainedPairEvent T τ L⁻¹) ≤
      ∫⁻ X, allRetainedPairStatistic T τ L⁻¹ X ∂wpProbability G g (n g)).trans
  apply hm.trans_eq
  congr 1
  ring

/-- Probability of the genuine WP event that contains every nested pair
satisfying both physical retention thresholds tends to zero at (Q.2). -/
theorem actual_dense_retained_pair_probability_tendsto_zero
    (MI : MirzakhaniIntegration G H T) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hw : PersistenceWindow P n) :
    Tendsto (fun g =>
      let L := Real.log ((n g : ℝ) + 2)
      wpProbability G g (n g) (retainedPairEvent T (L ^ 2 / denseS P g (n g)) L⁻¹))
      atTop (𝓝 0) :=
  actual_dense_retained_pair_probability_tendsto_zero_of_limit T MI n hn
    (persistence_dense_eta_log_eighth_tendsto_zero P n hn hw)

end WP.V5.Stage1.NestedPlanarOrbits
