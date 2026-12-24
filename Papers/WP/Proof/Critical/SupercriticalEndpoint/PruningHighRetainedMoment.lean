import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedPairs

/-! The original WP mixed inverse and length moment for a high ancestor
and a retained descendant in (Q.7). -/

noncomputable section
set_option autoImplicit false
universe u v w z

open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace WP.V5.Stage1.NestedPlanarOrbits

open WP.Critical WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.Stage1.NestedPlanar
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading
open WP.V5.DenseM2 WP.V5.DensePositiveMoments WP.V5.DenseCapCount WP.V5.DenseScales

/-- The original order is the high outer waist, then the retained inner
waist. The derivative interval starts strictly above zero for the inverse. -/
def highRetainedLengthMark (δ L : ℝ) (x : Fin 2 → ℝ) : ℝ≥0∞ :=
  if x 0 ∈ Ioc 0 δ ∧ x 1 ∈ Ioc 0 L then ENNReal.ofReal (x 1 / x 0) else 0

theorem highRetainedLengthMark_measurable (δ L : ℝ) : Measurable (highRetainedLengthMark δ L) := by
  unfold highRetainedLengthMark
  exact Measurable.ite
    ((measurableSet_Ioc.preimage (measurable_pi_apply 0)).inter
      (measurableSet_Ioc.preimage (measurable_pi_apply 1)))
    (ENNReal.measurable_ofReal.comp ((measurable_pi_apply 1).div (measurable_pi_apply 0)))
    measurable_const

theorem high_retained_length_kernel_le (V : (Fin 2 → ℝ) → ℝ)
    (δ L B : ℝ) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hV : ∀ x : Fin 2 → ℝ, x 0 ∈ Ioc 0 δ → x 1 ∈ Ioc 0 L → V x ≤ B) :
    (∫⁻ x : Fin 2 → ℝ in {x | ∀ i, 0 ≤ x i},
      highRetainedLengthMark δ L x * ENNReal.ofReal (V x) * ∏ i, ENNReal.ofReal (x i)) ≤
      ENNReal.ofReal (B * δ * L ^ 3) := by
  classical
  let windows : Fin 2 → Set ℝ := ![Ioc 0 δ, Ioc 0 L]
  let box := Set.pi Set.univ windows
  have hbox : MeasurableSet box := by
    apply MeasurableSet.pi (Set.to_countable _)
    intro i _
    fin_cases i <;> exact measurableSet_Ioc
  have hvol : volume box = ENNReal.ofReal δ * ENNReal.ofReal L := by
    rw [show box = Set.pi Set.univ windows from rfl, volume_pi_pi, Fin.prod_univ_two]
    change volume (Ioc (0 : ℝ) δ) * volume (Ioc (0 : ℝ) L) = _
    rw [Real.volume_Ioc, Real.volume_Ioc, sub_zero, sub_zero]
  have hpoint (x : Fin 2 → ℝ) :
      highRetainedLengthMark δ L x * ENNReal.ofReal (V x) * ∏ i, ENNReal.ofReal (x i) ≤
        box.indicator (fun _ => ENNReal.ofReal (B * L ^ 2)) x := by
    by_cases hx : x 0 ∈ Ioc 0 δ ∧ x 1 ∈ Ioc 0 L
    · have hxB : x ∈ box := by
        intro i _
        fin_cases i
        · exact hx.1
        · exact hx.2
      have hcancel : ENNReal.ofReal (x 1 / x 0) * ENNReal.ofReal (x 0) =
          ENNReal.ofReal (x 1) := by
        rw [← ENNReal.ofReal_mul (div_nonneg hx.2.1.le hx.1.1.le),
          div_mul_cancel₀ _ hx.1.1.ne']
      simp only [highRetainedLengthMark, ite_eq_left hx, Fin.prod_univ_two, indicator_of_mem hxB]
      calc
        _ = ENNReal.ofReal (V x) *
            ((ENNReal.ofReal (x 1 / x 0) * ENNReal.ofReal (x 0)) * ENNReal.ofReal (x 1)) := by
          ac_rfl
        _ = ENNReal.ofReal (V x) * ENNReal.ofReal ((x 1) ^ 2) := by
          rw [hcancel, ← ENNReal.ofReal_mul hx.2.1.le, pow_two]
        _ ≤ ENNReal.ofReal B * ENNReal.ofReal (L ^ 2) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (hV x hx.1 hx.2))
            (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx.2.1.le hx.2.2 2))
        _ = _ := by rw [← ENNReal.ofReal_mul hB]
    · simp only [highRetainedLengthMark, ite_eq_right hx, zero_mul, zero_le]
  calc
    _ ≤ ∫⁻ x : Fin 2 → ℝ, box.indicator (fun _ => ENNReal.ofReal (B * L ^ 2)) x :=
      lintegral_mono' Measure.restrict_le_self hpoint
    _ = ENNReal.ofReal (B * L ^ 2) * (ENNReal.ofReal δ * ENNReal.ofReal L) := by
      rw [lintegral_indicator_const hbox, hvol]
    _ = _ := by
      rw [← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_mul (mul_nonneg hB (sq_nonneg _))]
      congr 1
      ring

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)
  {g n : ℕ}

/-- The weighted sum over the original labelled two-waist path orbits at
one middle and inner cusp allocation. -/
def highRetainedAncestorStatistic (a b : ℕ) (τ δ : ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  subsetStatistic T pathSkeleton planarVertices (fun _ => 0)
    (rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (cuspNumbers n a b))
    (highRetainedLengthMark δ (min δ (physicalP * τ * ((b : ℝ) - 1)))) X

theorem highRetainedAncestorStatistic_measurable (MI : MirzakhaniIntegration G H T)
    (a b : ℕ) (τ δ : ℝ) :
    Measurable (highRetainedAncestorStatistic T (g := g) (n := n) a b τ δ) :=
  subsetStatistic_measurable T _ _ _ _ MI _ (highRetainedLengthMark_measurable _ _)

/-- Cancel the high period against its own WP length factor before
enlarging the retained period window. This gives the `δ τ³ (b-1)³`
factor. The volume envelope is evaluated at the original short cutoff. -/
theorem actual_high_retained_ancestor_type_mean_upper (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (a b : ℕ) (hb : 2 ≤ b) (hab : a + b ≤ n)
    (τ δ : ℝ) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) :
    (∫⁻ X, highRetainedAncestorStatistic T (g := g) (n := n) a b τ δ X
      ∂wpProbability G g n) ≤
      ENNReal.ofReal (Real.exp (2 * δ) * nestedPlanarPrefactor P g n a b *
        δ * (physicalP * τ * ((b : ℝ) - 1)) ^ 3) := by
  let L := min δ (physicalP * τ * ((b : ℝ) - 1))
  let B := Real.exp (2 * δ) * nestedPlanarPrefactor P g n a b
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hL : 0 ≤ L := le_min hδ (by
    exact mul_nonneg (mul_nonneg (by unfold physicalP; positivity) hτ) (by linarith))
  have hB : 0 ≤ B :=
    mul_nonneg (Real.exp_pos _).le (nested_prefactor_nonneg P g n a b hn)
  apply (actual_subset_probability_integral_le T pathSkeleton planarVertices (fun _ => 0)
    (rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (cuspNumbers n a b))
    MI hg hn _ (highRetainedLengthMark_measurable δ L)).trans
  refine (high_retained_length_kernel_le _ δ L B hδ hB ?_).trans ?_
  · intro x hx0 hx1
    apply actual_nested_class_volume_ratio_upper T (by omega) hn a b hab δ x
    intro i
    fin_cases i
    · exact ⟨hx0.1.le, hx0.2⟩
    · exact ⟨hx1.1.le, hx1.2.trans (min_le_left _ _)⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hL (min_le_right _ _) 3) (mul_nonneg hB hδ))

/-- The mixed ancestor statistic on the original WP space with all feasible
cusp allocations. -/
def allHighRetainedAncestorStatistic (τ δ : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ j : Fin n, ∑ k : Fin n, if j.val + 1 + (k.val + 2) ≤ n then
    highRetainedAncestorStatistic T (j.val + 1) (k.val + 2) τ δ X else 0

theorem allHighRetainedAncestorStatistic_measurable (MI : MirzakhaniIntegration G H T)
    (τ δ : ℝ) : Measurable (allHighRetainedAncestorStatistic T (g := g) (n := n) τ δ) := by
  unfold allHighRetainedAncestorStatistic
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro k _
  split_ifs
  · exact highRetainedAncestorStatistic_measurable T MI _ _ τ δ
  · exact measurable_const

private def ancestorPrefactor (P : PsiTheory) (g n : ℕ) (j k : Fin n) : ℝ :=
  if j.val + 1 + (k.val + 2) ≤ n then
    nestedPlanarPrefactor P g n (j.val + 1) (k.val + 2) * ((k.val : ℝ) + 1) ^ 3 else 0

private theorem ancestorPrefactor_nonneg (P : PsiTheory) (g n : ℕ) (hn : 1 ≤ n) (j k : Fin n) :
    0 ≤ ancestorPrefactor P g n j k := by
  unfold ancestorPrefactor
  split_ifs
  · exact mul_nonneg (nested_prefactor_nonneg P g n _ _ hn) (by positivity)
  · exact le_rfl

private theorem actual_all_ancestor_mean_le_prefactors (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (τ δ : ℝ) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) :
    (∫⁻ X, allHighRetainedAncestorStatistic T (g := g) (n := n) τ δ X
      ∂wpProbability G g n) ≤
      ENNReal.ofReal (Real.exp (2 * δ) * δ * (physicalP * τ) ^ 3 *
        ∑ j : Fin n, ∑ k : Fin n, ancestorPrefactor P g n j k) := by
  let f (j k : Fin n) (X : G.Moduli g n (fun _ => 0)) :=
    if j.val + 1 + (k.val + 2) ≤ n then
      highRetainedAncestorStatistic T (j.val + 1) (k.val + 2) τ δ X else 0
  let B : ℝ := Real.exp (2 * δ) * δ * (physicalP * τ) ^ 3
  have hB : 0 ≤ B := by dsimp [B, physicalP]; positivity
  have hF (j k : Fin n) : Measurable (f j k) := by
    dsimp only [f]
    split_ifs
    · exact highRetainedAncestorStatistic_measurable T MI _ _ τ δ
    · exact measurable_const
  have hi (j k : Fin n) :
      (∫⁻ X, f j k X ∂wpProbability G g n) ≤ ENNReal.ofReal (B * ancestorPrefactor P g n j k) := by
    dsimp only [f, ancestorPrefactor]
    split_ifs with hab
    · have h := actual_high_retained_ancestor_type_mean_upper T MI hg hn
        (j.val + 1) (k.val + 2) (by omega) hab τ δ hτ hδ
      refine h.trans_eq (congrArg ENNReal.ofReal ?_)
      dsimp only [B]
      push_cast
      ring
    · simp
  change (∫⁻ X, (∑ j : Fin n, ∑ k : Fin n, f j k X) ∂wpProbability G g n) ≤ _
  rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun k _ => hF j k))]
  simp_rw [lintegral_finsetSum _ (fun k _ => hF _ k)]
  have hu (j k : Fin n) : 0 ≤ B * ancestorPrefactor P g n j k :=
    mul_nonneg hB (ancestorPrefactor_nonneg P g n hn j k)
  calc
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, ENNReal.ofReal (B * ancestorPrefactor P g n j k) :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hi j k))
    _ = ENNReal.ofReal (∑ j : Fin n, ∑ k : Fin n, B * ancestorPrefactor P g n j k) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hu j k))]
      exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_sum_of_nonneg (fun k _ => hu j k)).symm
    _ = _ := by simp_rw [← Finset.mul_sum]; rfl

private theorem ancestor_prefactor_bound (P : PsiTheory) :
    ∃ A : ℝ, 0 < A ∧ ∀ g n : ℕ, 2 ≤ g →
      A ≤ min (2 * (g : ℝ) - 1) ((n - 1 : ℕ) : ℝ) →
      let x := primitiveSaddleX g n
      (∑ j : Fin n, ∑ k : Fin n, ancestorPrefactor P g n j k) ≤
        (3 * (n : ℝ) * x ^ 2 / (2 * physicalP ^ 2)) *
          (retainedTypeMoment P x n 1 * retainedTypeMoment P x n 3) := by
  obtain ⟨A, hA, hbound⟩ := actual_nested_prefactor_upper P
  refine ⟨A, hA, ?_⟩
  intro g n hg hsize
  dsimp only
  let x := primitiveSaddleX g n
  let m (j : Fin n) : ℝ := (j.val : ℝ) + 1
  let w (j : Fin n) := generalPlanarTypeWeight P (j.val + 2) x
  let F := 3 * (n : ℝ) * x ^ 2 / (4 * physicalP ^ 2)
  have hx := (primitive_saddle_mem_closed g n (by omega)).1
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hw (j : Fin n) : 0 ≤ w j := general_planar_type_weight_nonneg P _ _ hx
  have hm (j : Fin n) : 1 ≤ m j :=
    le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j.val)
  have hm0 (j : Fin n) : 0 ≤ m j := zero_le_one.trans (hm j)
  calc
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, 2 * F * ((m j ^ 1 * w j) * (m k ^ 3 * w k)) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      unfold ancestorPrefactor
      split_ifs with hab
      · have h := hbound g n hg hsize (j.val + 1) (k.val + 2) (by omega) (by omega) hab
        have hpref : nestedPlanarPrefactor P g n (j.val + 1) (k.val + 2) ≤
            F * (m j + 1) * w j * w k := by
          simpa only [F, m, w, x, Nat.cast_add, Nat.cast_one, Nat.add_assoc] using h
        calc
          _ ≤ (F * (m j + 1) * w j * w k) * m k ^ 3 :=
            mul_le_mul_of_nonneg_right hpref (pow_nonneg (hm0 k) _)
          _ = (F * w j * w k * m k ^ 3) * (m j + 1) := by ring
          _ ≤ (F * w j * w k * m k ^ 3) * (2 * m j) :=
            mul_le_mul_of_nonneg_left (by linarith [hm j])
              (mul_nonneg (mul_nonneg (mul_nonneg hF (hw j)) (hw k)) (pow_nonneg (hm0 k) _))
          _ = _ := by ring
      · exact mul_nonneg (mul_nonneg (by norm_num) hF)
          (mul_nonneg (mul_nonneg (pow_nonneg (hm0 j) _) (hw j))
            (mul_nonneg (pow_nonneg (hm0 k) _) (hw k)))
    _ = _ := by
      have hsum : (∑ j : Fin n, ∑ k : Fin n, (m j ^ 1 * w j) * (m k ^ 3 * w k)) =
          retainedTypeMoment P x n 1 * retainedTypeMoment P x n 3 := by
        unfold retainedTypeMoment
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [show 3 * (n : ℝ) * x ^ 2 / (2 * physicalP ^ 2) = 2 * F by dsimp [F]; ring]
      rw [← hsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

/-- The actual original high-ancestor/retained-descendant moment has the
first root contribution's `n δ τ³ ε^(-3/2)` scale on p. 213. -/
theorem actual_high_retained_ancestor_mean_upper_uniform (MI : MirzakhaniIntegration G H T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ, DenseGrowth n → ∀ᶠ g in atTop, ∀ τ δ : ℝ, 0 ≤ τ → 0 ≤ δ → δ ≤ 1 →
      (∫⁻ X, allHighRetainedAncestorStatistic T (g := g) (n := n g) τ δ X
        ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (C * (n g : ℝ) * δ * τ ^ 3 * (denseEpsilon g (n g)) ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨A, hA, hsum⟩ := ancestor_prefactor_bound P
  obtain ⟨C₁, hC₁, hM1⟩ := retained_type_moment_one_bound P
  obtain ⟨C₃, hC₃, hM3⟩ := actual_moment_critical_bound P 3 (by norm_num)
  have hxC := Analysis.critical_x_pos
  have hP : 0 < physicalP := by unfold physicalP; positivity
  let D := 3 * xCritical ^ 2 / (2 * physicalP ^ 2)
  refine ⟨Real.exp 2 * physicalP ^ 3 * D * C₁ * C₃, by dsimp [D]; positivity, ?_⟩
  intro n hn
  have ht := DenseShifts.dense_saddle_tendsto_left n hn
  have hninf := DenseShifts.dense_cusps_tendsto n hn
  filter_upwards [eventually_ge_atTop 3, hninf.eventually_ge_atTop 1,
    primitive_planar_size_eventually n hninf A, ht.eventually self_mem_nhdsWithin,
    ht.eventually ((eventually_gt_nhds hxC).filter_mono nhdsWithin_le_nhds),
    ht.eventually hM1, ht.eventually hM3] with g hg hng hsize hxlt hxpos hm₁ hm₃
  intro τ δ hτ hδ hδ₁
  let x := primitiveSaddleX g (n g)
  let e := denseEpsilon g (n g)
  let M := retainedTypeMoment P x (n g)
  have hx : x ∈ Ico (0 : ℝ) xCritical := ⟨hxpos.le, hxlt⟩
  have hT p : 0 ≤ M p := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (by positivity) (general_planar_type_weight_nonneg P _ _ hx.1))
  have h3 : M 3 ≤ C₃ * e ^ (-(3 / 2) : ℝ) := by
    apply (retained_type_moment_le_areaMoment P x hx _ 3 (by norm_num)).trans
    convert hm₃ using 1; norm_num [e, denseEpsilon]
  have hcoef : 3 * (n g : ℝ) * x ^ 2 / (2 * physicalP ^ 2) ≤ D * (n g : ℝ) := by
    calc
      _ ≤ 3 * (n g : ℝ) * xCritical ^ 2 / (2 * physicalP ^ 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2.le 2) (by positivity))
          (by positivity)
      _ = _ := by dsimp [D]; ring
  have hW : (∑ j : Fin (n g), ∑ k : Fin (n g), ancestorPrefactor P g (n g) j k) ≤
      D * (n g : ℝ) * (C₁ * (C₃ * e ^ (-(3 / 2) : ℝ))) :=
    (hsum g (n g) (by omega) hsize).trans
      (mul_le_mul hcoef (mul_le_mul (hm₁ _) h3 (hT 3) hC₁.le)
        (mul_nonneg (hT 1) (hT 3)) (by dsimp [D]; positivity))
  apply (actual_all_ancestor_mean_le_prefactors T MI hg hng τ δ hτ hδ).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (Real.exp 2 * δ * (physicalP * τ) ^ 3) *
        (D * (n g : ℝ) * (C₁ * (C₃ * e ^ (-(3 / 2) : ℝ)))) := by
      apply mul_le_mul _ hW
        (Finset.sum_nonneg (fun j _ =>
          Finset.sum_nonneg (fun k _ => ancestorPrefactor_nonneg P g (n g) hng j k)))
        (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith)) hδ) (by positivity)
    _ = _ := by dsimp only [e]; ring

theorem actual_high_retained_ancestor_mean_upper (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop, ∀ τ δ : ℝ, 0 ≤ τ → 0 ≤ δ → δ ≤ 1 →
      (∫⁻ X, allHighRetainedAncestorStatistic T (g := g) (n := n g) τ δ X
        ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (C * (n g : ℝ) * δ * τ ^ 3 * (denseEpsilon g (n g)) ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨K, hK, h⟩ := actual_high_retained_ancestor_mean_upper_uniform T MI
  exact ⟨K, hK, h n hn⟩

theorem high_retained_nested_path_witness (C : CollarGeometry G H T)
    (hg : 17 ≤ g) (X : G.Moduli g n (fun _ => 0)) (outer inner : H.Primitive g n X)
    (S₀ S₁ : Finset (Fin n)) (hs₀ : H.planarSide outer = some S₀)
    (hs₁ : H.planarSide inner = some S₁) (hproper : S₁ ⊂ S₀)
    (δ : ℝ) (hδ : δ < 2 * Real.arsinh 1)
    (hL₀ : H.length outer ≤ δ) (hL₁ : H.length inner ≤ δ) :
    ∃ (a : ℕ) (p : RootedOrbits T pathSkeleton planarVertices (fun _ => 0)),
      1 ≤ a ∧ 2 ≤ S₁.card ∧ a + S₁.card ≤ n ∧ a + S₁.card = S₀.card ∧
      p ∈ rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (cuspNumbers n a S₁.card) ∧
      T.orbitMem p.val X (![outer, inner]) := by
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
  have hp₀ := (T.planarSide_iff o X γ ho (by omega) 0 S₀).mp hs₀
  have hp₁ := (T.planarSide_iff o X γ ho (by omega) 1 S₁).mp hs₁
  have hS₁ := H.planar_stable inner S₁ hs₁
  obtain ⟨F, hroot, hinner, houter⟩ := NestedPlanarRecognition.nested_planar_cut_realization
    (T.cut o) (by omega) (T.cut_connected o) (T.cut_euler o) S₀ S₁ hp₀ hp₁ hproper
    (Finset.card_pos.mp (by omega))
  have hclass := realized_path_class_membership T hg o F hroot
  obtain ⟨ha, hb, hab⟩ := realized_path_cusp_ranges T o F hroot
  rw [hinner] at hclass hb hab
  rw [hinner] at houter
  exact ⟨cutCuspHistogram F.cusps 1, ⟨o, F, hroot⟩, ha, hb, hab, houter, hclass, ho⟩

set_option maxHeartbeats 600000 in
-- The sum runs over all labelled original orbit fibers.
/-- Every distinct ordered high-ancestor/retained-descendant pair on the
original surface contributes its physical length ratio to the marked sum. -/
theorem high_retained_ancestor_weight_sum_le_statistic
    (C : CollarGeometry G H T) (hg : 17 ≤ g)
    (X : G.Moduli g n (fun _ => 0)) (τ δ : ℝ) (hδ : δ < 2 * Real.arsinh 1)
    (s : Finset (H.Primitive g n X × H.Primitive g n X))
    (hEligible : ∀ q ∈ s, ∃ S₀ S₁ : Finset (Fin n),
      H.planarSide q.1 = some S₀ ∧ H.planarSide q.2 = some S₁ ∧ S₁ ⊂ S₀ ∧
      H.length q.1 ≤ δ ∧ H.length q.2 ≤ δ ∧
      H.length q.2 ≤ physicalP * τ * ((S₁.card : ℝ) - 1)) :
    (∑ q ∈ s, ENNReal.ofReal (H.length q.2 / H.length q.1)) ≤
      allHighRetainedAncestorStatistic T τ δ X := by
  classical
  let classes (j k : Fin n) :=
    rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (g := g) (n := n)
      (cuspNumbers n (j.val + 1) (k.val + 2))
  let Ω := Σ j : Fin n, Σ k : Fin n, Σ p : ↥(classes j k),
    {γ : Fin 2 → H.Primitive g n X // T.orbitMem p.val.val X γ}
  let mark (k : Fin n) := highRetainedLengthMark δ
    (min δ (physicalP * τ * (((k.val + 2 : ℕ) : ℝ) - 1)))
  let weight (w : Ω) : ℝ≥0∞ :=
    if w.1.val + 1 + (w.2.1.val + 2) ≤ n then
      mark w.2.1 (fun i => H.length (w.2.2.2.val i))
    else 0
  have hWitness (q : ↥s) : ∃ w : Ω,
      w.2.2.2.val = (![q.val.1, q.val.2] : Fin 2 → H.Primitive g n X) ∧
      weight w = ENNReal.ofReal (H.length q.val.2 / H.length q.val.1) := by
    obtain ⟨S₀, S₁, hs₀, hs₁, hSub, hL₀, hL₁, hτ⟩ := hEligible q.val q.property
    obtain ⟨a, p, ha, hb, hab, _, hp, ho⟩ :=
      high_retained_nested_path_witness T C hg X q.val.1 q.val.2 S₀ S₁
        hs₀ hs₁ hSub δ hδ hL₀ hL₁
    let j : Fin n := ⟨a - 1, by omega⟩
    let k : Fin n := ⟨S₁.card - 2, by omega⟩
    have hj : j.val + 1 = a := by dsimp [j]; omega
    have hk : k.val + 2 = S₁.card := by dsimp [k]; omega
    have hp' : p ∈ classes j k := by simpa only [classes, hj, hk] using hp
    refine ⟨⟨j, k, ⟨p, hp'⟩, ⟨![q.val.1, q.val.2], ho⟩⟩, rfl, ?_⟩
    dsimp only [weight, mark, highRetainedLengthMark]
    rw [hj, hk, ite_eq_left hab]
    apply ite_eq_left
    exact ⟨⟨H.length_pos _, hL₀⟩, ⟨H.length_pos _, le_min hL₁ hτ⟩⟩
  choose f hf hValue using hWitness
  have hInjective : Function.Injective f := by
    intro p q hpq
    have h := (hf p).symm.trans
      ((congrArg (fun w : Ω => w.2.2.2.val) hpq).trans (hf q))
    exact Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1))
  have hSum : ∑' w : Ω, weight w = allHighRetainedAncestorStatistic T τ δ X := by
    unfold Ω allHighRetainedAncestorStatistic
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
        T.orbitSum p.val (mark k) X
      change (∑ p : ↥(classes j k), integrand p.val) = ∑ p ∈ classes j k, integrand p
      exact Finset.sum_coe_sort (classes j k) integrand
    · simp [weight, hv]
  calc
    _ = ∑' q : ↥s, ENNReal.ofReal (H.length q.val.2 / H.length q.val.1) := by
      rw [tsum_fintype]
      exact (Finset.sum_coe_sort s (fun q => ENNReal.ofReal (H.length q.2 / H.length q.1))).symm
    _ = ∑' q : ↥s, weight (f q) := by simp only [hValue]
    _ ≤ ∑' w : Ω, weight w := ENNReal.tsum_comp_le_tsum_of_injective hInjective weight
    _ = _ := hSum

end WP.V5.Stage1.NestedPlanarOrbits
