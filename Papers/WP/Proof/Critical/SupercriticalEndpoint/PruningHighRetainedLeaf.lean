import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningHighRetainedMoment

/-! The leaf component moment in (Q.7), evaluated as a nested pair observable
on the original WP surface. Summing the marked pairs directly gives the bound
without constructing a WP probability measure on the individual leaf. -/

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

private theorem reversed_length_kernel_le (V : (Fin 2 → ℝ) → ℝ)
    (δ L B : ℝ) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hV : ∀ x : Fin 2 → ℝ, x 0 ∈ Ioc 0 L → x 1 ∈ Ioc 0 δ → V x ≤ B) :
    (∫⁻ x : Fin 2 → ℝ in {x | ∀ i, 0 ≤ x i},
      highRetainedLengthMark δ L (reversePair x) * ENNReal.ofReal (V x) *
        ∏ i, ENNReal.ofReal (x i)) ≤ ENNReal.ofReal (B * δ * L ^ 3) := by
  let domain := {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i}
  have hdomain : MeasurableSet domain := by
    have heq : domain = ⋂ i : Fin 2, (fun x : Fin 2 → ℝ => x i) ⁻¹' Ici (0 : ℝ) := by
      ext x
      simp [domain]
    rw [heq]
    exact MeasurableSet.iInter (fun i => measurableSet_Ici.preimage (measurable_pi_apply i))
  have hμ : MeasurePreserving reversePair volume volume :=
    volume_measurePreserving_piCongrLeft _ _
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
  exact high_retained_length_kernel_le (V ∘ reversePair) δ L B hδ hB
    (fun x hx₀ hx₁ => hV _ (by simpa only [reversePair_zero]) (by simpa only [reversePair_one]))

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)
  {g n : ℕ}

private def leafAreaWeight (a b : ℕ) : ℝ :=
  (((b : ℝ) - 1) / (((a + b : ℕ) : ℝ) - 1)) ^ 2

private def leafLengthMark (a b : ℕ) (τ δ : ℝ) (x : Fin 2 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (leafAreaWeight a b) * highRetainedLengthMark δ
    (min δ (physicalP * τ * (((a + b : ℕ) : ℝ) - 1))) (reversePair x)

private theorem leafLengthMark_measurable (a b : ℕ) (τ δ : ℝ) :
    Measurable (leafLengthMark a b τ δ) :=
  measurable_const.mul ((highRetainedLengthMark_measurable _ _).comp reversePair.measurable)

/-- The leaf pair contribution for one middle and inner cusp allocation.
The retained waist is the outer curve and the inverse weight belongs to the
high inner curve. -/
def highRetainedLeafStatistic (a b : ℕ) (τ δ : ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  subsetStatistic T pathSkeleton planarVertices (fun _ => 0)
    (rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (cuspNumbers n a b))
    (leafLengthMark a b τ δ) X

theorem highRetainedLeafStatistic_measurable (MI : MirzakhaniIntegration G H T)
    (a b : ℕ) (τ δ : ℝ) :
    Measurable (highRetainedLeafStatistic T (g := g) (n := n) a b τ δ) :=
  subsetStatistic_measurable T _ _ _ _ MI _ (leafLengthMark_measurable _ _ _ _)

theorem actual_high_retained_leaf_type_mean_upper (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (a b : ℕ) (hb : 2 ≤ b) (hab : a + b ≤ n)
    (τ δ : ℝ) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) :
    (∫⁻ X, highRetainedLeafStatistic T (g := g) (n := n) a b τ δ X
      ∂wpProbability G g n) ≤
      ENNReal.ofReal (Real.exp (2 * δ) * nestedPlanarPrefactor P g n a b *
        δ * (physicalP * τ) ^ 3 * ((((a + b : ℕ) : ℝ) - 1) * ((b : ℝ) - 1) ^ 2)) := by
  let k : ℝ := ((a + b : ℕ) : ℝ) - 1
  let L := min δ (physicalP * τ * k)
  let B := Real.exp (2 * δ) * nestedPlanarPrefactor P g n a b
  have hk : 0 < k := by
    have h : 2 ≤ a + b := by omega
    dsimp [k]
    have h' : (2 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have hL : 0 ≤ L := le_min hδ
    (mul_nonneg (mul_nonneg (by unfold physicalP; positivity) hτ) hk.le)
  have hB : 0 ≤ B :=
    mul_nonneg (Real.exp_pos _).le (nested_prefactor_nonneg P g n a b hn)
  apply (actual_subset_probability_integral_le T pathSkeleton planarVertices (fun _ => 0)
    (rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (cuspNumbers n a b))
    MI hg hn _ (leafLengthMark_measurable _ _ _ _)).trans
  unfold leafLengthMark
  simp only [mul_assoc (ENNReal.ofReal (leafAreaWeight a b))]
  rw [lintegral_const_mul' _ _ (by simp : ENNReal.ofReal (leafAreaWeight a b) ≠ ⊤)]
  have hker := reversed_length_kernel_le _ δ L B hδ hB (fun x hx₀ hx₁ => by
    apply actual_nested_class_volume_ratio_upper T (by omega) hn a b hab δ x
    intro i
    fin_cases i
    · exact ⟨hx₀.1.le, hx₀.2.trans (min_le_left _ _)⟩
    · exact ⟨hx₁.1.le, hx₁.2⟩)
  refine (mul_le_mul' le_rfl hker).trans ?_
  have hWeight : 0 ≤ leafAreaWeight a b := sq_nonneg _
  rw [← ENNReal.ofReal_mul hWeight]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ leafAreaWeight a b * (B * δ * (physicalP * τ * k) ^ 3) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL (min_le_right _ _) 3)
          (mul_nonneg hB hδ)) hWeight
    _ = _ := by
      change ((((b : ℝ) - 1) / k) ^ 2) * (B * δ * (physicalP * τ * k) ^ 3) =
        B * δ * (physicalP * τ) ^ 3 * (k * ((b : ℝ) - 1) ^ 2)
      field_simp [hk.ne']

/-- The mixed leaf statistic on the original WP space with all feasible
cusp allocations. -/
def allHighRetainedLeafStatistic (τ δ : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ j : Fin n, ∑ k : Fin n, if j.val + 1 + (k.val + 2) ≤ n then
    highRetainedLeafStatistic T (j.val + 1) (k.val + 2) τ δ X else 0

theorem allHighRetainedLeafStatistic_measurable (MI : MirzakhaniIntegration G H T)
    (τ δ : ℝ) : Measurable (allHighRetainedLeafStatistic T (g := g) (n := n) τ δ) := by
  unfold allHighRetainedLeafStatistic
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro k _
  split_ifs
  · exact highRetainedLeafStatistic_measurable T MI _ _ τ δ
  · exact measurable_const

private def leafPrefactor (P : PsiTheory) (g n : ℕ) (j k : Fin n) : ℝ :=
  if j.val + 1 + (k.val + 2) ≤ n then
    nestedPlanarPrefactor P g n (j.val + 1) (k.val + 2) * (((j.val : ℝ) + 1) + ((k.val : ℝ) + 1)) *
      ((k.val : ℝ) + 1) ^ 2 else 0

private theorem leafPrefactor_nonneg (P : PsiTheory) (g n : ℕ) (hn : 1 ≤ n) (j k : Fin n) :
    0 ≤ leafPrefactor P g n j k := by
  unfold leafPrefactor
  split_ifs
  · exact mul_nonneg (mul_nonneg (nested_prefactor_nonneg P g n _ _ hn)
      (by positivity)) (by positivity)
  · exact le_rfl

private theorem actual_all_leaf_mean_le_prefactors (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (τ δ : ℝ) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) :
    (∫⁻ X, allHighRetainedLeafStatistic T (g := g) (n := n) τ δ X
      ∂wpProbability G g n) ≤
      ENNReal.ofReal (Real.exp (2 * δ) * δ * (physicalP * τ) ^ 3 *
        ∑ j : Fin n, ∑ k : Fin n, leafPrefactor P g n j k) := by
  let f (j k : Fin n) (X : G.Moduli g n (fun _ => 0)) :=
    if j.val + 1 + (k.val + 2) ≤ n then
      highRetainedLeafStatistic T (j.val + 1) (k.val + 2) τ δ X else 0
  let B : ℝ := Real.exp (2 * δ) * δ * (physicalP * τ) ^ 3
  have hB : 0 ≤ B := by dsimp [B, physicalP]; positivity
  have hF (j k : Fin n) : Measurable (f j k) := by
    dsimp only [f]
    split_ifs
    · exact highRetainedLeafStatistic_measurable T MI _ _ τ δ
    · exact measurable_const
  have hi (j k : Fin n) :
      (∫⁻ X, f j k X ∂wpProbability G g n) ≤ ENNReal.ofReal (B * leafPrefactor P g n j k) := by
    dsimp only [f, leafPrefactor]
    split_ifs with hab
    · have h := actual_high_retained_leaf_type_mean_upper T MI hg hn
        (j.val + 1) (k.val + 2) (by omega) hab τ δ hτ hδ
      refine h.trans_eq (congrArg ENNReal.ofReal ?_)
      dsimp only [B]
      push_cast
      ring
    · simp
  change (∫⁻ X, (∑ j : Fin n, ∑ k : Fin n, f j k X) ∂wpProbability G g n) ≤ _
  rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun k _ => hF j k))]
  simp_rw [lintegral_finsetSum _ (fun k _ => hF _ k)]
  have hu (j k : Fin n) : 0 ≤ B * leafPrefactor P g n j k :=
    mul_nonneg hB (leafPrefactor_nonneg P g n hn j k)
  calc
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, ENNReal.ofReal (B * leafPrefactor P g n j k) :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hi j k))
    _ = ENNReal.ofReal (∑ j : Fin n, ∑ k : Fin n, B * leafPrefactor P g n j k) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hu j k))]
      exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_sum_of_nonneg (fun k _ => hu j k)).symm
    _ = _ := by simp_rw [← Finset.mul_sum]; rfl


private theorem leaf_prefactor_bound (P : PsiTheory) :
    ∃ A : ℝ, 0 < A ∧ ∀ g n : ℕ, 2 ≤ g →
      A ≤ min (2 * (g : ℝ) - 1) ((n - 1 : ℕ) : ℝ) →
      let x := primitiveSaddleX g n
      let M := retainedTypeMoment P x n
      (∑ j : Fin n, ∑ k : Fin n, leafPrefactor P g n j k) ≤
        (3 * (n : ℝ) * x ^ 2 / (2 * physicalP ^ 2)) * (M 2 * M 2 + M 1 * M 3) := by
  obtain ⟨A, hA, hbound⟩ := actual_nested_prefactor_upper P
  refine ⟨A, hA, ?_⟩
  intro g n hg hsize
  dsimp only
  let x := primitiveSaddleX g n
  let m (j : Fin n) : ℝ := (j.val : ℝ) + 1
  let w (j : Fin n) := generalPlanarTypeWeight P (j.val + 2) x
  let F := 3 * (n : ℝ) * x ^ 2 / (4 * physicalP ^ 2)
  let t (p : ℕ) (j : Fin n) := m j ^ p * w j
  have hx := (primitive_saddle_mem_closed g n (by omega)).1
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
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, 2 * F * (t 2 j * t 2 k + t 1 j * t 3 k) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      unfold leafPrefactor
      split_ifs with hab
      · have h := hbound g n hg hsize (j.val + 1) (k.val + 2) (by omega) (by omega) hab
        have hpref : nestedPlanarPrefactor P g n (j.val + 1) (k.val + 2) ≤
            F * (m j + 1) * w j * w k := by
          simpa only [F, m, w, x, Nat.cast_add, Nat.cast_one, Nat.add_assoc] using h
        change nestedPlanarPrefactor P g n (j.val + 1) (k.val + 2) *
          (m j + m k) * m k ^ 2 ≤ _
        calc
          _ ≤ (F * (m j + 1) * w j * w k) * (m j + m k) * m k ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpref (add_nonneg (hm0 j) (hm0 k)))
              (sq_nonneg _)
          _ = F * w j * w k * (m j + m k) * m k ^ 2 * (m j + 1) := by ring
          _ ≤ F * w j * w k * (m j + m k) * m k ^ 2 * (2 * m j) :=
            mul_le_mul_of_nonneg_left (by linarith [hm j])
              (mul_nonneg
                (mul_nonneg (mul_nonneg (mul_nonneg hF (hw j)) (hw k))
                  (add_nonneg (hm0 j) (hm0 k))) (sq_nonneg _))
          _ = _ := by dsimp [t]; ring
      · exact mul_nonneg (mul_nonneg (by norm_num) hF)
          (add_nonneg (mul_nonneg (ht 2 j) (ht 2 k)) (mul_nonneg (ht 1 j) (ht 3 k)))
    _ = _ := by
      rw [show 3 * (n : ℝ) * x ^ 2 / (2 * physicalP ^ 2) = 2 * F by dsimp [F]; ring]
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hfactor 2 2, hfactor 1 3]

/-- The actual WP contribution of all marked retained leaves to (Q.7)
has scale `n δ τ³ ε^(-3/2)`. The cusp weight squared is included before
summing the two-waist path families. -/
theorem actual_high_retained_leaf_mean_upper_uniform (MI : MirzakhaniIntegration G H T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ, DenseGrowth n → ∀ᶠ g in atTop, ∀ τ δ : ℝ, 0 ≤ τ → 0 ≤ δ → δ ≤ 1 →
      (∫⁻ X, allHighRetainedLeafStatistic T (g := g) (n := n g) τ δ X
        ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (C * (n g : ℝ) * δ * τ ^ 3 * (denseEpsilon g (n g)) ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨A, hA, hsum⟩ := leaf_prefactor_bound P
  obtain ⟨C₁, hC₁, hM1⟩ := retained_type_moment_one_bound P
  obtain ⟨C₂, hC₂, hM2⟩ := actual_moment_critical_bound P 2 (by norm_num)
  obtain ⟨C₃, hC₃, hM3⟩ := actual_moment_critical_bound P 3 (by norm_num)
  have hxC := Analysis.critical_x_pos
  have hP : 0 < physicalP := by unfold physicalP; positivity
  let D := 3 * xCritical ^ 2 / (2 * physicalP ^ 2)
  refine ⟨Real.exp 2 * physicalP ^ 3 * D * (C₂ * C₂ + C₁ * C₃), by dsimp [D]; positivity, ?_⟩
  intro n hn
  have ht := DenseShifts.dense_saddle_tendsto_left n hn
  have hninf := DenseShifts.dense_cusps_tendsto n hn
  filter_upwards [eventually_ge_atTop 3, hninf.eventually_ge_atTop 1,
    primitive_planar_size_eventually n hninf A, ht.eventually self_mem_nhdsWithin,
    ht.eventually ((eventually_gt_nhds hxC).filter_mono nhdsWithin_le_nhds),
    ht.eventually hM1, ht.eventually hM2, ht.eventually hM3] with
    g hg hng hsize hxlt hxpos hm₁ hm₂ hm₃
  intro τ δ hτ hδ hδ₁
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
  have h3 : M 3 ≤ C₃ * e ^ (-(3 / 2) : ℝ) := by
    apply (retained_type_moment_le_areaMoment P x hx _ 3 (by norm_num)).trans
    convert hm₃ using 1; norm_num [e, denseEpsilon]
  have hmul : e ^ (-(1 / 2) : ℝ) * e ^ (-(1 / 2) : ℝ) ≤ e ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add he]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have hprod : M 2 * M 2 + M 1 * M 3 ≤
      (C₂ * C₂ + C₁ * C₃) * e ^ (-(3 / 2) : ℝ) := by
    have h22 := mul_le_mul h2 h2 (hT 2) (by positivity)
    have h13 := mul_le_mul (hm₁ (n g)) h3 (hT 3) hC₁.le
    calc
      _ ≤ (C₂ * e ^ (-(1 / 2) : ℝ)) * (C₂ * e ^ (-(1 / 2) : ℝ)) +
          C₁ * (C₃ * e ^ (-(3 / 2) : ℝ)) := add_le_add h22 h13
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hmul (mul_nonneg hC₂.le hC₂.le)]
  have hcoef : 3 * (n g : ℝ) * x ^ 2 / (2 * physicalP ^ 2) ≤ D * (n g : ℝ) := by
    calc
      _ ≤ 3 * (n g : ℝ) * xCritical ^ 2 / (2 * physicalP ^ 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2.le 2) (by positivity))
          (by positivity)
      _ = _ := by dsimp [D]; ring
  have hW : (∑ j : Fin (n g), ∑ k : Fin (n g), leafPrefactor P g (n g) j k) ≤
      D * (n g : ℝ) * ((C₂ * C₂ + C₁ * C₃) * e ^ (-(3 / 2) : ℝ)) :=
    (hsum g (n g) (by omega) hsize).trans
      (mul_le_mul hcoef hprod
        (add_nonneg (mul_nonneg (hT 2) (hT 2)) (mul_nonneg (hT 1) (hT 3)))
        (by dsimp [D]; positivity))
  apply (actual_all_leaf_mean_le_prefactors T MI hg hng τ δ hτ hδ).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (Real.exp 2 * δ * (physicalP * τ) ^ 3) *
        (D * (n g : ℝ) * ((C₂ * C₂ + C₁ * C₃) * e ^ (-(3 / 2) : ℝ))) := by
      apply mul_le_mul _ hW
        (Finset.sum_nonneg (fun j _ => Finset.sum_nonneg
          (fun k _ => leafPrefactor_nonneg P g (n g) hng j k)))
        (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith)) hδ) (by positivity)
    _ = _ := by dsimp only [e]; ring

theorem actual_high_retained_leaf_mean_upper (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop, ∀ τ δ : ℝ, 0 ≤ τ → 0 ≤ δ → δ ≤ 1 →
      (∫⁻ X, allHighRetainedLeafStatistic T (g := g) (n := n g) τ δ X
        ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (C * (n g : ℝ) * δ * τ ^ 3 * (denseEpsilon g (n g)) ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨K, hK, h⟩ := actual_high_retained_leaf_mean_upper_uniform T MI
  exact ⟨K, hK, h n hn⟩

set_option maxHeartbeats 600000 in
-- The sum runs over all labelled original orbit fibers.
/-- Every selected ordered retained-leaf/high-inner pair on the original
surface contributes its area-weighted physical length ratio to the marked sum. -/
theorem high_retained_leaf_weight_sum_le_statistic
    (C : CollarGeometry G H T) (hg : 17 ≤ g)
    (X : G.Moduli g n (fun _ => 0)) (τ δ : ℝ) (hδ : δ < 2 * Real.arsinh 1)
    (s : Finset (H.Primitive g n X × H.Primitive g n X))
    (S₀ S₁ : H.Primitive g n X × H.Primitive g n X → Finset (Fin n))
    (hEligible : ∀ q ∈ s,
      H.planarSide q.1 = some (S₀ q) ∧ H.planarSide q.2 = some (S₁ q) ∧ S₁ q ⊂ S₀ q ∧
      H.length q.1 ≤ δ ∧ H.length q.2 ≤ δ ∧
      H.length q.1 ≤ physicalP * τ * (((S₀ q).card : ℝ) - 1)) :
    (∑ q ∈ s, ENNReal.ofReal
      (((((S₁ q).card : ℝ) - 1) / (((S₀ q).card : ℝ) - 1)) ^ 2 *
        (H.length q.1 / H.length q.2))) ≤ allHighRetainedLeafStatistic T τ δ X := by
  classical
  let classes (j k : Fin n) :=
    rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (g := g) (n := n)
      (cuspNumbers n (j.val + 1) (k.val + 2))
  let Ω := Σ j : Fin n, Σ k : Fin n, Σ p : ↥(classes j k),
    {γ : Fin 2 → H.Primitive g n X // T.orbitMem p.val.val X γ}
  let mark (j k : Fin n) := leafLengthMark (j.val + 1) (k.val + 2) τ δ
  let weightOf (q : H.Primitive g n X × H.Primitive g n X) : ℝ≥0∞ :=
    ENNReal.ofReal (((((S₁ q).card : ℝ) - 1) / (((S₀ q).card : ℝ) - 1)) ^ 2 *
      (H.length q.1 / H.length q.2))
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
    dsimp only [weight, mark, leafLengthMark, leafAreaWeight, weightOf]
    rw [hj, hk, ite_eq_left hab, hcard]
    simp only [highRetainedLengthMark, reversePair_zero, reversePair_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hwindow : H.length q.val.2 ∈ Ioc 0 δ ∧
        H.length q.val.1 ∈ Ioc 0 (min δ (physicalP * τ * (((S₀ q.val).card : ℝ) - 1))) :=
      ⟨⟨H.length_pos _, hL₁⟩, ⟨H.length_pos _, le_min hL₀ hτ⟩⟩
    rw [ite_eq_left hwindow, ENNReal.ofReal_mul (sq_nonneg _)]
  choose f hf hValue using hWitness
  have hInjective : Function.Injective f := by
    intro p q hpq
    have h := (hf p).symm.trans
      ((congrArg (fun w : Ω => w.2.2.2.val) hpq).trans (hf q))
    exact Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1))
  have hSum : ∑' w : Ω, weight w = allHighRetainedLeafStatistic T τ δ X := by
    unfold Ω allHighRetainedLeafStatistic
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
