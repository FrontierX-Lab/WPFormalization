import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningHighRetainedMoment

/-! The two nested orderings of the root-centering term in (Q.7).
Both observables are sums over the original labelled two-waist path orbits. -/

noncomputable section
set_option autoImplicit false
universe u v w z

open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace WP.V5.Stage1.NestedPlanarOrbits

open WP.Critical WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.Stage1.NestedPlanar
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading
open WP.V5.DenseM2 WP.V5.DensePositiveMoments WP.V5.DenseCapCount WP.V5.DenseScales

private def reversePair : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap 0 1)

private theorem reversePair_zero (x : Fin 2 → ℝ) : reversePair x 0 = x 1 := by
  simp [reversePair, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

private theorem reversePair_one (x : Fin 2 → ℝ) : reversePair x 1 = x 0 := by
  simp [reversePair, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

private theorem reversePair_reverse (x : Fin 2 → ℝ) : reversePair (reversePair x) = x := by
  funext i
  fin_cases i
  · change reversePair (reversePair x) 0 = x 0
    rw [reversePair_zero, reversePair_one]
  · change reversePair (reversePair x) 1 = x 1
    rw [reversePair_one, reversePair_zero]

private def orderedLengthMark (outerHigh : Bool) (δ L : ℝ) (x : Fin 2 → ℝ) : ℝ≥0∞ :=
  highRetainedLengthMark δ L (if outerHigh then x else reversePair x)

private theorem orderedLengthMark_measurable (outerHigh : Bool) (δ L : ℝ) :
    Measurable (orderedLengthMark outerHigh δ L) := by
  cases outerHigh
  · exact (highRetainedLengthMark_measurable δ L).comp reversePair.measurable
  · exact highRetainedLengthMark_measurable δ L

private theorem ordered_length_kernel_le (outerHigh : Bool) (V : (Fin 2 → ℝ) → ℝ)
    (δ L B : ℝ) (hδ : 0 ≤ δ) (hL : L ≤ δ) (hB : 0 ≤ B)
    (hV : ∀ x : Fin 2 → ℝ, (∀ i, x i ∈ Icc 0 δ) → V x ≤ B) :
    (∫⁻ x : Fin 2 → ℝ in {x | ∀ i, 0 ≤ x i},
      orderedLengthMark outerHigh δ L x * ENNReal.ofReal (V x) *
        ∏ i, ENNReal.ofReal (x i)) ≤ ENNReal.ofReal (B * δ * L ^ 3) := by
  have hBound (x : Fin 2 → ℝ) (h₀ : x 0 ∈ Ioc 0 δ) (h₁ : x 1 ∈ Ioc 0 L) :
      ∀ i, x i ∈ Icc 0 δ := by
    intro i
    fin_cases i
    · exact ⟨h₀.1.le, h₀.2⟩
    · exact ⟨h₁.1.le, h₁.2.trans hL⟩
  cases outerHigh
  · let domain := {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i}
    have hdomain : MeasurableSet domain := by
      have heq : domain = ⋂ i : Fin 2, (fun x : Fin 2 → ℝ => x i) ⁻¹' Ici (0 : ℝ) := by
        ext x
        simp [domain]
      rw [heq]
      exact MeasurableSet.iInter (fun i => measurableSet_Ici.preimage (measurable_pi_apply i))
    have hμ : MeasurePreserving reversePair volume volume :=
      volume_measurePreserving_piCongrLeft _ _
    change (∫⁻ x : Fin 2 → ℝ in domain,
      highRetainedLengthMark δ L (reversePair x) * ENNReal.ofReal (V x) *
        ∏ i, ENNReal.ofReal (x i)) ≤ _
    rw [← lintegral_indicator hdomain, hμ.lintegral_map_equiv _ reversePair]
    have hchange : ∀ x : Fin 2 → ℝ, reversePair x ∈ domain ↔ x ∈ domain := by
      intro x
      change (∀ i, 0 ≤ reversePair x i) ↔ (∀ i, 0 ≤ x i)
      simp only [Fin.forall_fin_two, reversePair_zero, reversePair_one]
      exact and_comm
    have hrewrite :
        (∫⁻ x : Fin 2 → ℝ, domain.indicator
          (fun y => highRetainedLengthMark δ L (reversePair y) * ENNReal.ofReal (V y) *
            ∏ i, ENNReal.ofReal (y i)) (reversePair x)) =
          ∫⁻ x : Fin 2 → ℝ in domain,
            highRetainedLengthMark δ L x * ENNReal.ofReal (V (reversePair x)) *
              ∏ i, ENNReal.ofReal (x i) := by
      rw [← lintegral_indicator hdomain]
      apply lintegral_congr
      intro x
      simp only [indicator, hchange, reversePair_reverse, Fin.prod_univ_two,
        reversePair_zero, reversePair_one, mul_comm (ENNReal.ofReal (x 1))]
    rw [hrewrite]
    exact high_retained_length_kernel_le (V ∘ reversePair) δ L B hδ hB (fun x h₀ h₁ => by
      apply hV
      intro i
      fin_cases i
      · change reversePair x 0 ∈ Icc 0 δ
        rw [reversePair_zero]
        exact hBound x h₀ h₁ 1
      · change reversePair x 1 ∈ Icc 0 δ
        rw [reversePair_one]
        exact hBound x h₀ h₁ 0)
  · exact high_retained_length_kernel_le V δ L B hδ hB (fun x h₀ h₁ => hV x (hBound x h₀ h₁))

private def highCuspMass (outerHigh : Bool) (a b : ℕ) : ℝ :=
  if outerHigh then ((a + b : ℕ) : ℝ) - 1 else (b : ℝ) - 1

private def retainedCuspMass (outerHigh : Bool) (a b : ℕ) : ℝ :=
  highCuspMass (!outerHigh) a b

private theorem retainedCuspMass_nonneg (outerHigh : Bool) (a b : ℕ) (hb : 2 ≤ b) :
    0 ≤ retainedCuspMass outerHigh a b := by
  cases outerHigh
  · change 0 ≤ ((a + b : ℕ) : ℝ) - 1
    have h : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ a + b by omega)
    exact sub_nonneg.mpr h
  · change 0 ≤ (b : ℝ) - 1
    have h : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    exact sub_nonneg.mpr h

private def centerLengthMark (outerHigh : Bool) (n a b : ℕ) (τ δ : ℝ) (x : Fin 2 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((highCuspMass outerHigh a b / (n : ℝ)) ^ 2) *
    orderedLengthMark outerHigh δ (min δ (physicalP * τ * retainedCuspMass outerHigh a b)) x

private theorem centerLengthMark_measurable (outerHigh : Bool) (n a b : ℕ) (τ δ : ℝ) :
    Measurable (centerLengthMark outerHigh n a b τ δ) :=
  measurable_const.mul (orderedLengthMark_measurable _ _ _)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)
  {g n : ℕ}

/-- The normalized squared high-side cusp mass weights each ordered
two-waist path, with the strictly positive high period in the denominator. -/
def nestedRootCenterStatistic (outerHigh : Bool) (a b : ℕ) (τ δ : ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  subsetStatistic T pathSkeleton planarVertices (fun _ => 0)
    (rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (cuspNumbers n a b))
    (centerLengthMark outerHigh n a b τ δ) X

theorem nestedRootCenterStatistic_measurable (MI : MirzakhaniIntegration G H T)
    (outerHigh : Bool) (a b : ℕ) (τ δ : ℝ) :
    Measurable (nestedRootCenterStatistic T (g := g) (n := n) outerHigh a b τ δ) :=
  subsetStatistic_measurable T _ _ _ _ MI _ (centerLengthMark_measurable _ _ _ _ _ _)

private theorem nested_root_center_type_mean_upper (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (outerHigh : Bool) (a b : ℕ) (hb : 2 ≤ b) (hab : a + b ≤ n)
    (τ δ : ℝ) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) :
    (∫⁻ X, nestedRootCenterStatistic T (g := g) (n := n) outerHigh a b τ δ X
      ∂wpProbability G g n) ≤
      ENNReal.ofReal (Real.exp (2 * δ) * nestedPlanarPrefactor P g n a b *
        δ * (physicalP * τ) ^ 3 *
        (highCuspMass outerHigh a b ^ 2 * retainedCuspMass outerHigh a b ^ 3 / (n : ℝ) ^ 2)) := by
  let L := min δ (physicalP * τ * retainedCuspMass outerHigh a b)
  let B := Real.exp (2 * δ) * nestedPlanarPrefactor P g n a b
  have hR := retainedCuspMass_nonneg outerHigh a b hb
  have hL : 0 ≤ L := le_min hδ (mul_nonneg (mul_nonneg (by unfold physicalP; positivity) hτ) hR)
  have hB : 0 ≤ B :=
    mul_nonneg (Real.exp_pos _).le (nested_prefactor_nonneg P g n a b hn)
  apply (actual_subset_probability_integral_le T pathSkeleton planarVertices (fun _ => 0)
    (rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (cuspNumbers n a b))
    MI hg hn _ (centerLengthMark_measurable _ _ _ _ _ _)).trans
  unfold centerLengthMark
  simp only [mul_assoc (ENNReal.ofReal ((highCuspMass outerHigh a b / (n : ℝ)) ^ 2))]
  rw [lintegral_const_mul' _ _ (by simp)]
  have hker := ordered_length_kernel_le outerHigh _ δ L B hδ (min_le_left _ _) hB
    (actual_nested_class_volume_ratio_upper T (by omega) hn a b hab δ)
  refine (mul_le_mul' le_rfl hker).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (highCuspMass outerHigh a b / (n : ℝ)) ^ 2 *
        (B * δ * (physicalP * τ * retainedCuspMass outerHigh a b) ^ 3) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL (min_le_right _ _) 3)
          (mul_nonneg hB hδ)) (sq_nonneg _)
    _ = _ := by dsimp only [B]; rw [div_pow]; ring

/-- The original WP nested root-centering observable, with all feasible
cusp allocations in the given high/retained ordering. -/
def allNestedRootCenterStatistic (outerHigh : Bool) (τ δ : ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ j : Fin n, ∑ k : Fin n, if j.val + 1 + (k.val + 2) ≤ n then
    nestedRootCenterStatistic T outerHigh (j.val + 1) (k.val + 2) τ δ X else 0

theorem allNestedRootCenterStatistic_measurable (MI : MirzakhaniIntegration G H T)
    (outerHigh : Bool) (τ δ : ℝ) :
    Measurable (allNestedRootCenterStatistic T (g := g) (n := n) outerHigh τ δ) := by
  unfold allNestedRootCenterStatistic
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro k _
  split_ifs
  · exact nestedRootCenterStatistic_measurable T MI _ _ _ _ _
  · exact measurable_const

private def centerPrefactor (P : PsiTheory) (g n : ℕ) (outerHigh : Bool) (j k : Fin n) : ℝ :=
  if j.val + 1 + (k.val + 2) ≤ n then
    nestedPlanarPrefactor P g n (j.val + 1) (k.val + 2) *
      (highCuspMass outerHigh (j.val + 1) (k.val + 2) ^ 2 *
        retainedCuspMass outerHigh (j.val + 1) (k.val + 2) ^ 3 / (n : ℝ) ^ 2)
  else 0

private theorem centerPrefactor_nonneg (P : PsiTheory) (g n : ℕ) (hn : 1 ≤ n)
    (outerHigh : Bool) (j k : Fin n) :
    0 ≤ centerPrefactor P g n outerHigh j k := by
  unfold centerPrefactor
  split_ifs
  · have hr := retainedCuspMass_nonneg outerHigh (j.val + 1) (k.val + 2) (by omega)
    exact mul_nonneg (nested_prefactor_nonneg P g n _ _ hn)
      (div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr _)) (sq_nonneg _))
  · exact le_rfl

private theorem all_nested_root_center_mean_le_prefactors (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (outerHigh : Bool) (τ δ : ℝ) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) :
    (∫⁻ X, allNestedRootCenterStatistic T (g := g) (n := n) outerHigh τ δ X
      ∂wpProbability G g n) ≤
      ENNReal.ofReal (Real.exp (2 * δ) * δ * (physicalP * τ) ^ 3 *
        ∑ j : Fin n, ∑ k : Fin n, centerPrefactor P g n outerHigh j k) := by
  let f (j k : Fin n) (X : G.Moduli g n (fun _ => 0)) :=
    if j.val + 1 + (k.val + 2) ≤ n then
      nestedRootCenterStatistic T outerHigh (j.val + 1) (k.val + 2) τ δ X else 0
  let B : ℝ := Real.exp (2 * δ) * δ * (physicalP * τ) ^ 3
  have hB : 0 ≤ B := by dsimp [B, physicalP]; positivity
  have hF (j k : Fin n) : Measurable (f j k) := by
    dsimp only [f]
    split_ifs
    · exact nestedRootCenterStatistic_measurable T MI _ _ _ _ _
    · exact measurable_const
  have hi (j k : Fin n) :
      (∫⁻ X, f j k X ∂wpProbability G g n) ≤
        ENNReal.ofReal (B * centerPrefactor P g n outerHigh j k) := by
    dsimp only [f, centerPrefactor]
    split_ifs with hab
    · have h := nested_root_center_type_mean_upper T MI hg hn outerHigh
        (j.val + 1) (k.val + 2) (by omega) hab τ δ hτ hδ
      refine h.trans_eq (congrArg ENNReal.ofReal ?_)
      dsimp only [B]
      ring
    · simp
  change (∫⁻ X, (∑ j : Fin n, ∑ k : Fin n, f j k X) ∂wpProbability G g n) ≤ _
  rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun k _ => hF j k))]
  simp_rw [lintegral_finsetSum _ (fun k _ => hF _ k)]
  have hu (j k : Fin n) : 0 ≤ B * centerPrefactor P g n outerHigh j k :=
    mul_nonneg hB (centerPrefactor_nonneg P g n hn outerHigh j k)
  calc
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, ENNReal.ofReal (B * centerPrefactor P g n outerHigh j k) :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hi j k))
    _ = ENNReal.ofReal (∑ j : Fin n, ∑ k : Fin n, B * centerPrefactor P g n outerHigh j k) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hu j k))]
      exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_sum_of_nonneg (fun k _ => hu j k)).symm
    _ = _ := by simp_rw [← Finset.mul_sum]; rfl

private theorem center_cusp_polynomial_le (outerHigh : Bool) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (if outerHigh then x + y else y) ^ 2 * (if outerHigh then y else x + y) ^ 3 ≤
      4 * (x ^ 3 * y ^ 2 + y ^ 5) := by
  have hcube : (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
    nlinarith only [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y))]
  have hs : (x + y) ^ 3 * y ^ 2 ≤ 4 * (x ^ 3 * y ^ 2 + y ^ 5) :=
    (mul_le_mul_of_nonneg_right hcube (sq_nonneg y)).trans_eq (by ring)
  cases outerHigh
  · change y ^ 2 * (x + y) ^ 3 ≤ _
    simpa only [mul_comm (y ^ 2)] using hs
  · change (x + y) ^ 2 * y ^ 3 ≤ _
    refine le_trans ?_ hs
    have he : y ≤ x + y := le_add_of_nonneg_left hx
    have hp : 0 ≤ (x + y) ^ 2 * y ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left he hp]

private theorem center_prefactor_bound (P : PsiTheory) :
    ∃ A : ℝ, 0 < A ∧ ∀ g n : ℕ, 2 ≤ g → 1 ≤ n →
      A ≤ min (2 * (g : ℝ) - 1) ((n - 1 : ℕ) : ℝ) → ∀ outerHigh : Bool,
      let x := primitiveSaddleX g n
      let M := retainedTypeMoment P x n
      (∑ j : Fin n, ∑ k : Fin n, centerPrefactor P g n outerHigh j k) ≤
        (6 * x ^ 2 / physicalP ^ 2 / (n : ℝ)) * (M 4 * M 2 + M 1 * M 5) := by
  obtain ⟨A, hA, hbound⟩ := actual_nested_prefactor_upper P
  refine ⟨A, hA, ?_⟩
  intro g n hg hn hsize outerHigh
  dsimp only
  let x := primitiveSaddleX g n
  let m (j : Fin n) : ℝ := (j.val : ℝ) + 1
  let w (j : Fin n) := generalPlanarTypeWeight P (j.val + 2) x
  let F := 3 * (n : ℝ) * x ^ 2 / (4 * physicalP ^ 2)
  let t (p : ℕ) (j : Fin n) := m j ^ p * w j
  have hx := (primitive_saddle_mem_closed g n (by omega)).1
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hw (j : Fin n) : 0 ≤ w j := general_planar_type_weight_nonneg P _ _ hx
  have hm (j : Fin n) : 1 ≤ m j :=
    le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j.val)
  have hm0 (j : Fin n) : 0 ≤ m j := zero_le_one.trans (hm j)
  have ht (p : ℕ) (j : Fin n) : 0 ≤ t p j := mul_nonneg (pow_nonneg (hm0 j) _) (hw j)
  have hfactor (p q : ℕ) :
      (∑ j : Fin n, ∑ k : Fin n, t p j * t q k) =
        retainedTypeMoment P x n p * retainedTypeMoment P x n q := by
    change (∑ j : Fin n, ∑ k : Fin n, t p j * t q k) = (∑ j, t p j) * (∑ k, t q k)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  calc
    _ ≤ ∑ j : Fin n, ∑ k : Fin n,
        (8 * F / (n : ℝ) ^ 2) * (t 4 j * t 2 k + t 1 j * t 5 k) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      unfold centerPrefactor
      split_ifs with hab
      · have h := hbound g n hg hsize (j.val + 1) (k.val + 2) (by omega) (by omega) hab
        have hpref : nestedPlanarPrefactor P g n (j.val + 1) (k.val + 2) ≤
            F * (m j + 1) * w j * w k := by
          simpa only [F, m, w, x, Nat.cast_add, Nat.cast_one, Nat.add_assoc] using h
        have hHigh : highCuspMass outerHigh (j.val + 1) (k.val + 2) =
            if outerHigh then m j + m k else m k := by
          cases outerHigh <;> simp [highCuspMass, m, Nat.cast_add] <;> ring
        have hRet : retainedCuspMass outerHigh (j.val + 1) (k.val + 2) =
            if outerHigh then m k else m j + m k := by
          cases outerHigh <;> simp [retainedCuspMass, highCuspMass, m, Nat.cast_add] <;> ring
        let p := 4 * (m j ^ 3 * m k ^ 2 + m k ^ 5) / (n : ℝ) ^ 2
        have hp : 0 ≤ p := by dsimp [p]; positivity
        have hpoly := center_cusp_polynomial_le outerHigh (m j) (m k) (hm0 j) (hm0 k)
        calc
          _ ≤ nestedPlanarPrefactor P g n (j.val + 1) (k.val + 2) * p := by
            rw [hHigh, hRet]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpoly (sq_nonneg _))
              (nested_prefactor_nonneg P g n _ _ hn)
          _ ≤ (F * (m j + 1) * w j * w k) * p := mul_le_mul_of_nonneg_right hpref hp
          _ = (F * w j * w k * p) * (m j + 1) := by ring
          _ ≤ (F * w j * w k * p) * (2 * m j) :=
            mul_le_mul_of_nonneg_left (by linarith only [hm j])
              (mul_nonneg (mul_nonneg (mul_nonneg hF (hw j)) (hw k)) hp)
          _ = _ := by dsimp [p, t]; ring
      · exact mul_nonneg
          (div_nonneg (mul_nonneg (by norm_num) hF) (sq_nonneg _))
          (add_nonneg (mul_nonneg (ht 4 j) (ht 2 k)) (mul_nonneg (ht 1 j) (ht 5 k)))
    _ = _ := by
      rw [show 6 * x ^ 2 / physicalP ^ 2 / (n : ℝ) = 8 * F / (n : ℝ) ^ 2 by
        dsimp [F]
        field_simp [hn'.ne', show physicalP ≠ 0 by unfold physicalP; positivity]
        ring]
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hfactor 4 2, hfactor 1 5]

/-- The original WP expectation of either normalized nested root-centering
ordering is bounded by `C * δ * τ ^ 3 / n * ε ^ (-(7 / 2))`. -/
theorem actual_nested_root_center_mean_upper_uniform (MI : MirzakhaniIntegration G H T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ, DenseGrowth n → ∀ᶠ g in atTop, ∀ (outerHigh : Bool) (τ δ : ℝ),
      0 ≤ τ → 0 ≤ δ → δ ≤ 1 →
      (∫⁻ X, allNestedRootCenterStatistic T (g := g) (n := n g) outerHigh τ δ X
        ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (C * δ * τ ^ 3 / (n g : ℝ) * (denseEpsilon g (n g)) ^ (-(7 / 2) : ℝ)) := by
  obtain ⟨A, hA, hsum⟩ := center_prefactor_bound P
  obtain ⟨C₁, hC₁, hM1⟩ := retained_type_moment_one_bound P
  obtain ⟨C₂, hC₂, hM2⟩ := actual_moment_critical_bound P 2 (by norm_num)
  obtain ⟨C₄, hC₄, hM4⟩ := actual_moment_critical_bound P 4 (by norm_num)
  obtain ⟨C₅, hC₅, hM5⟩ := actual_moment_critical_bound P 5 (by norm_num)
  have hxC := Analysis.critical_x_pos
  have hP : 0 < physicalP := by unfold physicalP; positivity
  let D := 6 * xCritical ^ 2 / physicalP ^ 2
  refine ⟨Real.exp 2 * physicalP ^ 3 * D * (C₄ * C₂ + C₁ * C₅),
    by dsimp [D]; positivity, ?_⟩
  intro n hn
  have ht := DenseShifts.dense_saddle_tendsto_left n hn
  have hninf := DenseShifts.dense_cusps_tendsto n hn
  filter_upwards [eventually_ge_atTop 3, hninf.eventually_ge_atTop 1,
    primitive_planar_size_eventually n hninf A, ht.eventually self_mem_nhdsWithin,
    ht.eventually ((eventually_gt_nhds hxC).filter_mono nhdsWithin_le_nhds),
    ht.eventually hM1, ht.eventually hM2, ht.eventually hM4, ht.eventually hM5] with
    g hg hng hsize hxlt hxpos hm₁ hm₂ hm₄ hm₅
  intro outerHigh τ δ hτ hδ hδ₁
  let x := primitiveSaddleX g (n g)
  let e := denseEpsilon g (n g)
  let M := retainedTypeMoment P x (n g)
  have hx : x ∈ Ico (0 : ℝ) xCritical := ⟨hxpos.le, hxlt⟩
  have he : 0 < e := sub_pos.mpr ((div_lt_one hxC).mpr hxlt)
  have he₁ : e ≤ 1 := sub_le_self _ (div_nonneg hx.1 hxC.le)
  have hT p : 0 ≤ M p := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (by positivity) (general_planar_type_weight_nonneg P _ _ hx.1))
  have h2 : M 2 ≤ C₂ * e ^ (-(1 / 2) : ℝ) := by
    apply (retained_type_moment_le_areaMoment P x hx _ 2 (by norm_num)).trans
    convert hm₂ using 1; norm_num [e, denseEpsilon]
  have h4 : M 4 ≤ C₄ * e ^ (-(5 / 2) : ℝ) := by
    apply (retained_type_moment_le_areaMoment P x hx _ 4 (by norm_num)).trans
    convert hm₄ using 1; norm_num [e, denseEpsilon]
  have h5 : M 5 ≤ C₅ * e ^ (-(7 / 2) : ℝ) := by
    apply (retained_type_moment_le_areaMoment P x hx _ 5 (by norm_num)).trans
    convert hm₅ using 1; norm_num [e, denseEpsilon]
  have hmul : e ^ (-(5 / 2) : ℝ) * e ^ (-(1 / 2) : ℝ) ≤ e ^ (-(7 / 2) : ℝ) := by
    rw [← Real.rpow_add he]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have hprod : M 4 * M 2 + M 1 * M 5 ≤
      (C₄ * C₂ + C₁ * C₅) * e ^ (-(7 / 2) : ℝ) := by
    have h42 := mul_le_mul h4 h2 (hT 2) (by positivity)
    have h15 := mul_le_mul (hm₁ (n g)) h5 (hT 5) hC₁.le
    calc
      _ ≤ (C₄ * e ^ (-(5 / 2) : ℝ)) * (C₂ * e ^ (-(1 / 2) : ℝ)) +
          C₁ * (C₅ * e ^ (-(7 / 2) : ℝ)) := add_le_add h42 h15
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hmul (mul_nonneg hC₄.le hC₂.le)]
  have hcoef : 6 * x ^ 2 / physicalP ^ 2 / (n g : ℝ) ≤ D / (n g : ℝ) := by
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2.le 2) (by norm_num))
        (sq_nonneg _))
      (Nat.cast_nonneg _)
  have hW : (∑ j : Fin (n g), ∑ k : Fin (n g), centerPrefactor P g (n g) outerHigh j k) ≤
      D / (n g : ℝ) * ((C₄ * C₂ + C₁ * C₅) * e ^ (-(7 / 2) : ℝ)) :=
    (hsum g (n g) (by omega) hng hsize outerHigh).trans
      (mul_le_mul hcoef hprod
        (add_nonneg (mul_nonneg (hT 4) (hT 2)) (mul_nonneg (hT 1) (hT 5)))
        (by dsimp [D]; positivity))
  apply (all_nested_root_center_mean_le_prefactors T MI hg hng outerHigh τ δ hτ hδ).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (Real.exp 2 * δ * (physicalP * τ) ^ 3) *
        (D / (n g : ℝ) * ((C₄ * C₂ + C₁ * C₅) * e ^ (-(7 / 2) : ℝ))) := by
      apply mul_le_mul _ hW
        (Finset.sum_nonneg (fun j _ => Finset.sum_nonneg
          (fun k _ => centerPrefactor_nonneg P g (n g) hng outerHigh j k)))
        (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith)) hδ) (by positivity)
    _ = _ := by dsimp only [e]; ring

theorem actual_nested_root_center_mean_upper (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop, ∀ (outerHigh : Bool) (τ δ : ℝ),
      0 ≤ τ → 0 ≤ δ → δ ≤ 1 →
      (∫⁻ X, allNestedRootCenterStatistic T (g := g) (n := n g) outerHigh τ δ X
        ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (C * δ * τ ^ 3 / (n g : ℝ) * (denseEpsilon g (n g)) ^ (-(7 / 2) : ℝ)) := by
  obtain ⟨K, hK, h⟩ := actual_nested_root_center_mean_upper_uniform T MI
  exact ⟨K, hK, h n hn⟩

set_option maxHeartbeats 800000 in
-- The sum runs over the labelled original orbit fibers.
/-- Each ordered outer–inner pair contributes its normalized physical
length ratio with the squared high-side cusp weight. Either waist can be
the high one, according to `outerHigh`. -/
theorem nested_root_center_weight_sum_le_statistic
    (C : CollarGeometry G H T) (hg : 17 ≤ g)
    (X : G.Moduli g n (fun _ => 0)) (outerHigh : Bool) (τ δ : ℝ)
    (hδ : δ < 2 * Real.arsinh 1) (s : Finset (H.Primitive g n X × H.Primitive g n X))
    (S₀ S₁ : H.Primitive g n X × H.Primitive g n X → Finset (Fin n))
    (hEligible : ∀ q ∈ s,
      H.planarSide q.1 = some (S₀ q) ∧ H.planarSide q.2 = some (S₁ q) ∧ S₁ q ⊂ S₀ q ∧
      H.length q.1 ≤ δ ∧ H.length q.2 ≤ δ ∧
      (if outerHigh then H.length q.2 else H.length q.1) ≤
        physicalP * τ * (((if outerHigh then S₁ q else S₀ q).card : ℝ) - 1)) :
    (∑ q ∈ s, ENNReal.ofReal
      (((((if outerHigh then S₀ q else S₁ q).card : ℝ) - 1) / (n : ℝ)) ^ 2 *
        (if outerHigh then H.length q.2 / H.length q.1 else H.length q.1 / H.length q.2))) ≤
      allNestedRootCenterStatistic T outerHigh τ δ X := by
  classical
  let classes (j k : Fin n) :=
    rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (g := g) (n := n)
      (cuspNumbers n (j.val + 1) (k.val + 2))
  let Ω := Σ j : Fin n, Σ k : Fin n, Σ p : ↥(classes j k),
    {γ : Fin 2 → H.Primitive g n X // T.orbitMem p.val.val X γ}
  let mark (j k : Fin n) := centerLengthMark outerHigh n (j.val + 1) (k.val + 2) τ δ
  let weightOf (q : H.Primitive g n X × H.Primitive g n X) : ℝ≥0∞ :=
    ENNReal.ofReal (((((if outerHigh then S₀ q else S₁ q).card : ℝ) - 1) / (n : ℝ)) ^ 2 *
      (if outerHigh then H.length q.2 / H.length q.1 else H.length q.1 / H.length q.2))
  let weight (w : Ω) : ℝ≥0∞ :=
    if w.1.val + 1 + (w.2.1.val + 2) ≤ n then
      mark w.1 w.2.1 (fun i => H.length (w.2.2.2.val i))
    else 0
  have hWitness (q : ↥s) : ∃ w : Ω,
      w.2.2.2.val = (![q.val.1, q.val.2] : Fin 2 → H.Primitive g n X) ∧
      weight w = weightOf q.val := by
    obtain ⟨hs₀, hs₁, hSub, hL₀, hL₁, hτ⟩ := hEligible q.val q.property
    obtain ⟨a, p, ha, hb, hab, hcard, hp, ho⟩ :=
      high_retained_nested_path_witness T C hg X q.val.1 q.val.2 (S₀ q.val) (S₁ q.val)
        hs₀ hs₁ hSub δ hδ hL₀ hL₁
    let j : Fin n := ⟨a - 1, by omega⟩
    let k : Fin n := ⟨(S₁ q.val).card - 2, by omega⟩
    have hj : j.val + 1 = a := by dsimp [j]; omega
    have hk : k.val + 2 = (S₁ q.val).card := by dsimp [k]; omega
    have hp' : p ∈ classes j k := by simpa only [classes, hj, hk] using hp
    refine ⟨⟨j, k, ⟨p, hp'⟩, ⟨![q.val.1, q.val.2], ho⟩⟩, rfl, ?_⟩
    dsimp only [weight, mark, weightOf]
    rw [hj, hk, ite_eq_left hab]
    cases outerHigh
    · simp only [Bool.false_eq_true, ite_false, centerLengthMark, retainedCuspMass, highCuspMass,
        Bool.not_false, ite_true, orderedLengthMark, highRetainedLengthMark, reversePair_zero,
        reversePair_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hτ ⊢
      rw [hcard]
      have hw : H.length q.val.2 ∈ Ioc 0 δ ∧
          H.length q.val.1 ∈ Ioc 0 (min δ (physicalP * τ * (((S₀ q.val).card : ℝ) - 1))) :=
        ⟨⟨H.length_pos _, hL₁⟩, ⟨H.length_pos _, le_min hL₀ hτ⟩⟩
      rw [ite_eq_left hw, ENNReal.ofReal_mul (sq_nonneg _)]
    · simp only [ite_true, centerLengthMark, retainedCuspMass, highCuspMass, Bool.not_true,
        Bool.false_eq_true, ite_false, orderedLengthMark, highRetainedLengthMark,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hτ ⊢
      rw [hcard]
      have hw : H.length q.val.1 ∈ Ioc 0 δ ∧
          H.length q.val.2 ∈ Ioc 0 (min δ (physicalP * τ * (((S₁ q.val).card : ℝ) - 1))) :=
        ⟨⟨H.length_pos _, hL₀⟩, ⟨H.length_pos _, le_min hL₁ hτ⟩⟩
      rw [ite_eq_left hw, ENNReal.ofReal_mul (sq_nonneg _)]
  choose f hf hValue using hWitness
  have hInjective : Function.Injective f := by
    intro p q hpq
    have h := (hf p).symm.trans
      ((congrArg (fun w : Ω => w.2.2.2.val) hpq).trans (hf q))
    exact Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1))
  have hSum : ∑' w : Ω, weight w = allNestedRootCenterStatistic T outerHigh τ δ X := by
    unfold Ω allNestedRootCenterStatistic
    rw [ENNReal.tsum_sigma', tsum_fintype]
    apply Finset.sum_congr rfl
    intro j _
    rw [ENNReal.tsum_sigma', tsum_fintype]
    apply Finset.sum_congr rfl
    intro k _
    rw [ENNReal.tsum_sigma', tsum_fintype]
    by_cases hv : j.val + 1 + (k.val + 2) ≤ n
    · simp only [weight, ite_eq_left hv]
      let integrand
          (p : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) (g := g) (n := n)) :=
        T.orbitSum p.val (mark j k) X
      change (∑ p : ↥(classes j k), integrand p.val) = ∑ p ∈ classes j k, integrand p
      exact Finset.sum_coe_sort (classes j k) integrand
    · simp [weight, hv]
  calc
    _ = ∑' q : ↥s, weightOf q.val := by
      rw [tsum_fintype]
      exact (Finset.sum_coe_sort s weightOf).symm
    _ = ∑' q : ↥s, weight (f q) := by simp only [hValue]
    _ ≤ ∑' w : Ω, weight w := ENNReal.tsum_comp_le_tsum_of_injective hInjective weight
    _ = _ := hSum

end WP.V5.Stage1.NestedPlanarOrbits
