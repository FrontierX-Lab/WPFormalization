import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeWitnessGrowingBox

/-! A marked old waist retains its quadratic length factor in the
original unconditional WP witness integral. -/

noncomputable section

set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Critical.DisjointPants

open WP WP.External WP.Critical WP.V5.Stage1.TrueCutExpectation
open WP.V5.CoefficientsVolume WP.V5.CoefficientsVolume.Continuation
open Set Finset MeasureTheory Filter
open scoped ENNReal BigOperators _root_.Topology

open scoped Classical in
/-- A rectangular length box keeps both factors of every edge range:
one from Lebesgue volume and one from the twist measure. -/
private theorem rectangular_length_integral_le {k : ℕ} (u : Fin k → ℝ)
    (hu : ∀ i, 0 ≤ u i) (V : (Fin k → ℝ) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hV : ∀ x ∈ Icc 0 u, V x ≤ M) :
    (∫⁻ x : Fin k → ℝ,
      (Icc 0 u).indicator (fun _ => 1) x * ENNReal.ofReal (V x) * ∏ i, ENNReal.ofReal (x i)) ≤
      ENNReal.ofReal (M * (∏ i, u i)^2) := by
  let B := Icc (0 : Fin k → ℝ) u
  let P := ∏ i, u i
  have hP : 0 ≤ P := Finset.prod_nonneg (fun i _ => hu i)
  have hpoint (x : Fin k → ℝ) :
      B.indicator (fun _ => (1 : ℝ≥0∞)) x * ENNReal.ofReal (V x) * ∏ i, ENNReal.ofReal (x i) ≤
        B.indicator (fun _ => ENNReal.ofReal (M * P)) x := by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, one_mul, indicator_of_mem hx, ENNReal.ofReal_mul hM]
      apply mul_le_mul' (ENNReal.ofReal_le_ofReal (hV x hx))
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hx.1 i)]
      exact ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun i _ => hx.1 i) (fun i _ => hx.2 i))
    · simp only [indicator_of_notMem hx, zero_mul, le_refl]
  have hVolume : volume B = ENNReal.ofReal P := by
    change volume (Icc (0 : Fin k → ℝ) u) = _
    rw [Real.volume_Icc_pi]
    simp only [Pi.zero_apply, sub_zero, ENNReal.ofReal_prod_of_nonneg (fun i _ => hu i), P]
  refine (lintegral_mono hpoint).trans_eq ?_
  rw [lintegral_indicator_const measurableSet_Icc, hVolume, ← ENNReal.ofReal_mul (mul_nonneg hM hP)]
  congr 1
  ring

open scoped Classical in
private theorem marked_box_product_bound {k : ℕ} (j : Fin k) (s L : ℝ)
    (hs : 0 ≤ s) (hL : 0 ≤ L) :
    (∏ i : Fin k, if i = j then s else L + 1) ≤ s * (L + 1)^k := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left (show j = j from rfl)]
  apply mul_le_mul_of_nonneg_left _ hs
  calc
    _ = (L+1)^(k-1) := by
      rw [Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)),
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]
    _ ≤ (L+1)^k := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)
  {g n k : ℕ}

open scoped Classical in
private theorem marked_one_waist_kernel_le
    (o : T.Orbit g n k) (hk : 1 ≤ k) (ι : Fin 1 ↪ Fin k)
    (s B L : ℝ) (hs : 0 ≤ s) (hsL : s ≤ L) (hBL : B ≤ L) :
    (∫⁻ x : Fin k → ℝ in {x | ∀ i, 0 ≤ x i},
      movingWitnessLengthTest ι (fun _ => Icc 0 s) B x *
        ENNReal.ofReal ((T.cut o).volumeProduct G x) * ∏ i, ENNReal.ofReal (x i)) ≤
      ENNReal.ofReal
        (Real.exp (3*(k:ℝ)*(L+1)) * s^2 *
          (∏ c : Fin (T.cut o).components,
            cuspVolume G ((T.cut o).genus c) ((T.cut o).boundaryCount c))) := by
  let D := T.cut o
  let V₀ := ∏ c : Fin D.components, cuspVolume G (D.genus c) (D.boundaryCount c)
  let M := Real.exp ((k:ℝ)*(L+1)) * V₀
  let u (i : Fin k) := if i = ι 0 then s else L+1
  have hL : 0 ≤ L := hs.trans hsL
  have h₀ : 0 ≤ V₀ := Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le h₀
  have hu (i : Fin k) : 0 ≤ u i := by
    unfold u
    split
    · exact hs
    · linarith
  have huL (i : Fin k) : u i ≤ L+1 := by
    unfold u
    split
    · linarith
    · exact le_rfl
  have hVol (x : Fin k → ℝ) (hx : x ∈ Icc (0 : Fin k → ℝ) u) :
      D.volumeProduct G x ≤ M := by
    have hBound := (cut_volume_product_bounds (G := G) D (T.cut_stable o)
      (CutGraphData.boundaryCount_pos D hk (T.cut_connected o)) x hx.1).2
    apply hBound.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) h₀)
    calc
      ∑ i, x i ≤ ∑ _ : Fin k, (L+1) := Finset.sum_le_sum fun i _ => (hx.2 i).trans (huL i)
      _ = _ := by simp [mul_add]
  have hpoint (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
      movingWitnessLengthTest ι (fun _ => Icc 0 s) B x ≤
      (Icc (0 : Fin k → ℝ) u).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    by_cases h : x ∈ movingWitnessLengthBox ι (fun _ => Icc 0 s) B
    · have hb : x ∈ Icc (0 : Fin k → ℝ) u := by
        refine ⟨hx,?_⟩
        intro i
        by_cases hi : i = ι 0
        · subst i
          change x (ι 0) ≤ (if ι 0 = ι 0 then s else L+1)
          rw [ite_eq_left (show ι 0 = ι 0 from rfl)]
          exact (h.1 0).2
        · have hn : i ∉ range ι := by
            rintro ⟨j,rfl⟩
            exact hi (congrArg ι (Subsingleton.elim j 0))
          have hm : i ∈ univ.filter (· ∉ range ι) := mem_filter.mpr ⟨mem_univ _,hn⟩
          change x i ≤ (if i = ι 0 then s else L+1)
          rw [ite_eq_right hi]
          linarith [(single_le_sum (fun j _ => hx j) hm).trans (h.2.trans hBL)]
      simp only [movingWitnessLengthTest, indicator_of_mem h, indicator_of_mem hb, le_refl]
    · simp only [movingWitnessLengthTest, indicator_of_notMem h, zero_le]
  have hMass :
      (∫⁻ x : Fin k → ℝ in {x | ∀ i, 0 ≤ x i},
        movingWitnessLengthTest ι (fun _ => Icc 0 s) B x *
          ENNReal.ofReal (D.volumeProduct G x) * ∏ i, ENNReal.ofReal (x i)) ≤
        ENNReal.ofReal (M*(∏ i, u i)^2) := by
    calc
      _ ≤ ∫⁻ x : Fin k → ℝ in {x | ∀ i, 0 ≤ x i},
          (Icc (0 : Fin k → ℝ) u).indicator (fun _ => 1) x *
            ENNReal.ofReal (D.volumeProduct G x) * ∏ i, ENNReal.ofReal (x i) := by
        apply setLIntegral_mono' (show MeasurableSet (Ici (0 : Fin k → ℝ)) from measurableSet_Ici)
        intro x hx
        exact mul_le_mul' (mul_le_mul' (hpoint x hx) le_rfl) le_rfl
      _ ≤ ∫⁻ x : Fin k → ℝ,
          (Icc (0 : Fin k → ℝ) u).indicator (fun _ => 1) x *
            ENNReal.ofReal (D.volumeProduct G x) * ∏ i, ENNReal.ofReal (x i) :=
        lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
      _ ≤ _ := rectangular_length_integral_le u hu _ M hM hVol
  apply hMass.trans
  apply ENNReal.ofReal_le_ofReal
  have hProd := marked_box_product_bound (ι 0) s L hs hL
  have hPow : (L+1)^k ≤ Real.exp ((k:ℝ)*(L+1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (L+1)]) _
  have hSq : (∏ i, u i)^2 ≤ s^2*(Real.exp ((k:ℝ)*(L+1)))^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => hu i))
      (hProd.trans (mul_le_mul_of_nonneg_left hPow hs)) _
  calc
    M*(∏ i, u i)^2 ≤ M*(s^2*(Real.exp ((k:ℝ)*(L+1)))^2) :=
      mul_le_mul_of_nonneg_left hSq hM
    _ = _ := by
      dsimp only [M,V₀,D]
      rw [show 3*(k:ℝ)*(L+1) = (k:ℝ)*(L+1) + ((k:ℝ)*(L+1) + (k:ℝ)*(L+1)) by ring,
        Real.exp_add, Real.exp_add]
      ring

open scoped Classical in
private theorem unit_test_le_marked_window {k : ℕ} (hk : k ≤ 3)
    (ι : Fin 1 ↪ Fin k) (x : Fin k → ℝ) :
    cutLengthTest k 1 x ≤ movingWitnessLengthTest ι (fun _ => Icc 0 1) 3 x := by
  by_cases h : x ∈ cutLengthBox k 1
  · have hExact : x ∈ movingWitnessLengthBox ι (fun _ => Icc 0 1) 3 := by
      refine ⟨fun j => ⟨h.1 (ι j), h.2 (ι j)⟩,?_⟩
      let J : Finset (Fin k) := univ.filter (· ∉ range ι)
      calc
        ∑ j ∈ J, x j ≤ ∑ _ ∈ J, (1 : ℝ) := Finset.sum_le_sum (fun j _ => h.2 j)
        _ = (J.card : ℝ) := by simp
        _ ≤ 3 := by
          exact_mod_cast (Finset.card_le_univ J).trans (by simpa using hk)
    simp only [cutLengthTest, movingWitnessLengthTest, indicator_of_mem h,
      indicator_of_mem hExact, le_refl]
  · simp only [cutLengthTest, indicator_of_notMem h, zero_le]

open scoped Classical in
/-- With one distinguished original waist, its physical interval contributes
an explicit quadratic factor to the Campbell bound. All other edges are
controlled by the shared length budget. -/
theorem moving_marked_witness_single_waist_bound
    (MI : MirzakhaniIntegration G H T) (hg : 3 ≤ g) (hn : 1 ≤ n)
    (W : ∀ ν : Fin 3, (Fin 1 ↪ Fin (1+ν.val)) → T.Orbit g n (1+ν.val) → Prop)
    (s B L : ℝ) (hs : 0 ≤ s) (hsL : s ≤ L) (hBL : B ≤ L) :
    (∫⁻ X, movingMarkedWitnessCount T W (fun _ => Icc 0 s) B X ∂wpProbability G g n) ≤
      (ENNReal.ofReal (Real.exp (9*(L+1))*s^2)*64) *
        (∫⁻ X, movingMarkedWitnessCount T W (fun _ => Icc 0 1) 3 X ∂wpProbability G g n) := by
  let M := MovingWitnessMark T g n 1 W
  let μ := wpProbability G g n
  let F := ENNReal.ofReal (Real.exp (9*(L+1))*s^2)
  let U (m : M) (X : G.Moduli g n (fun _=>0)) :=
    T.orbitSum m.2.2.val (cutLengthTest (1+m.1.val) 1) X
  let w (m : M) := ∫⁻ x : Fin (1+m.1.val) → ℝ in {x | ∀ j, 0 ≤ x j},
    movingWitnessLengthTest m.2.1 (fun _ => Icc 0 s) B x *
      ENNReal.ofReal ((T.cut m.2.2.val).volumeProduct G x) * ∏ j, ENNReal.ofReal (x j)
  let d := G.wpMeasure g n (fun _ => 0) univ
  have hs0 : WP.Stable g n := by unfold WP.Stable; omega
  have hDen : 0 < cuspVolume G g n := actual_cusp_volume_positive P G g n hs0 hn
  have hd : d = ENNReal.ofReal (cuspVolume G g n) := by
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ hs0 (by simp))).symm
  have hK (m : M) : 1 + m.1.val ≤ 3 := by have := m.1.isLt; omega
  have hTerm (m : M) : d⁻¹ * (T.coefficient m.2.2.val * w m) ≤
      (F * 64) * (∫⁻ X, U m X ∂μ) := by
    let e := 1 + m.1.val
    let o := m.2.2.val
    let D := T.cut o
    let V₀ := ∏ j : Fin D.components, cuspVolume G (D.genus j) (D.boundaryCount j)
    let A := Real.exp (3*(e:ℝ)*(L+1))*s^2
    have hMass : w m ≤ ENNReal.ofReal (A*V₀) :=
      marked_one_waist_kernel_le T o (by omega) m.2.1 s B L hs hsL hBL
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hAL : ENNReal.ofReal A ≤ F := by
      have he : (e : ℝ) ≤ 3 := by exact_mod_cast hK m
      have hL : 0 ≤ L + 1 := by linarith
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr he) hL])) (sq_nonneg s)
    have hFour : ENNReal.ofReal ((4:ℝ)^e) ≤ (64 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal
        ((pow_le_pow_right₀ (by norm_num) (hK m)).trans_eq (by norm_num))
    calc
      _ ≤ d⁻¹ * (T.coefficient o * ENNReal.ofReal (A*V₀)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hMass)
      _ = ENNReal.ofReal A * (T.coefficient o * ENNReal.ofReal (V₀/cuspVolume G g n)) := by
        rw [hd,ENNReal.ofReal_mul hA,ENNReal.ofReal_div_of_pos hDen,div_eq_mul_inv]
        ac_rfl
      _ ≤ F * (ENNReal.ofReal ((4:ℝ)^e) * ∫⁻ X, U m X ∂μ) := by
        apply mul_le_mul' hAL
        exact cut_orbit_cusp_mass_le_unit_box T MI hg hn (by omega) o
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul' hFour le_rfl)
  have hSum :
      (∑ m : M, ∫⁻ X, U m X ∂μ) ≤
        ∫⁻ X, movingMarkedWitnessCount T W (fun _ => Icc 0 1) 3 X ∂μ := by
    rw [← lintegral_finsetSum]
    · apply lintegral_mono
      intro X
      unfold movingMarkedWitnessCount
      apply Finset.sum_le_sum
      intro m _
      unfold U MulticurveTopology.orbitSum
      exact ENNReal.tsum_le_tsum (fun x => unit_test_le_marked_window (hK m) m.2.1 _)
    · intro m _
      exact MI.orbitSum_measurable m.2.2.val _ (cutLengthTest_measurable (1+m.1.val) 1)
  rw [moving_marked_witness_integral T W MI hg _ (fun _ => measurableSet_Icc), Finset.mul_sum]
  have h := Finset.sum_le_sum (fun m (_ : m ∈ (univ : Finset M)) => hTerm m)
  calc
    _ ≤ ∑ m : M, (F*64) * (∫⁻ X, U m X ∂μ) := h
    _ = (F*64) * ∑ m : M, (∫⁻ X, U m X ∂μ) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul' le_rfl hSum

open scoped Classical in
/-- The literal one-mark unconditional rejection integral has a uniform
polynomial genus loss with its old waist factor still present. -/
theorem moving_marked_one_waist_expectation_rate
    (MI : MirzakhaniIntegration G H T) (n : ℕ → ℕ) (A : ℝ) (hA : 0 < A)
    (hn : ∀ᶠ g in atTop, 1 ≤ n g ∧ (n g : ℝ) ≤ A * Real.sqrt g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop, ∀ s B L : ℝ, 0 ≤ s → s ≤ L → B ≤ L →
      (∫⁻ X, movingMarkedWitnessCount T
        (fun _ _ o => Nonempty (NumericBadRoot (T.cut o) 1))
        (fun _ : Fin 1 => Icc 0 s) B X ∂wpProbability G g (n g)) ≤
      ENNReal.ofReal (C * Real.exp (9 * (L + 1)) * s ^ 2 * (g : ℝ) ^ ((-1 : ℝ) / 2)) := by
  obtain ⟨D,hD,hUnit⟩ := critical_boundedComplexCutFamilyCount_half_bounded_sequences
    T MI 3 3 (by norm_num) A hA
  let m : ℕ := ∑ ν : Fin 3, Fintype.card (Fin 1 ↪ Fin (1+ν.val))
  let C := 64*((m + 1 : ℕ) : ℝ)*D
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hUnit n hn, hn, eventually_ge_atTop (7 : ℕ)] with g hUnit hgN hg
  intro s B L hs hsL hBL
  let W (ν : Fin 3) (_ : Fin 1 ↪ Fin (1+ν.val)) (o : T.Orbit g (n g) (1+ν.val)) :=
    Nonempty (NumericBadRoot (T.cut o) 1)
  let μ := wpProbability G g (n g)
  let F := ENNReal.ofReal (Real.exp (9*(L+1))*s^2)
  have hFirst :=
    moving_marked_witness_single_waist_bound T MI (by omega : 3 ≤ g) hgN.1 W s B L hs hsL hBL
  have hUnitW :
      (∫⁻ X, movingMarkedWitnessCount T W (fun _ : Fin 1 => Icc 0 1) 3 X ∂μ) ≤
        (m : ℝ≥0∞) * ∫⁻ X, boundedComplexCutFamilyCount T 3 3 X ∂μ := by
    apply (lintegral_mono (fun X => moving_marked_witness_le_complex_family T W 1 (by decide)
      (by rw [Nat.ceil_one]; omega) (fun _ _ _ h => h)
      (fun _ => Icc 0 1) 3 3 (fun _ => Icc_subset_Icc_right (by norm_num)) le_rfl X)).trans_eq
    rw [lintegral_const_mul _ (boundedComplexCutFamilyCount_measurable T MI 3 3)]
    simp only [m,Nat.cast_sum]
  change (∫⁻ X, movingMarkedWitnessCount T W (fun _ : Fin 1 => Icc 0 s) B X ∂μ) ≤ _
  calc
    _ ≤ (F*64) * ∫⁻ X, movingMarkedWitnessCount T W (fun _ : Fin 1 => Icc 0 1) 3 X ∂μ := hFirst
    _ ≤ (F*64) * ((m:ℝ≥0∞) * ENNReal.ofReal (D*(g:ℝ)^((-1:ℝ)/2))) :=
      mul_le_mul' le_rfl (hUnitW.trans (mul_le_mul' le_rfl hUnit))
    _ ≤ (F*64) * (((m+1:ℕ):ℝ≥0∞) * ENNReal.ofReal (D*(g:ℝ)^((-1:ℝ)/2))) := by
      have hm : (m:ℝ≥0∞) ≤ ((m+1:ℕ):ℝ≥0∞) := Nat.cast_le.mpr (Nat.le_succ m)
      exact mul_le_mul' le_rfl (mul_le_mul' hm le_rfl)
    _ = ENNReal.ofReal ((Real.exp (9*(L+1))*s^2*64) *
        (((m+1:ℕ):ℝ)*(D*(g:ℝ)^((-1:ℝ)/2)))) := by
      have hF : ENNReal.ofReal (Real.exp (9*(L+1))*s^2*64) = F*64 := by
        exact (ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (9*(L+1))*s^2)).trans
          (congrArg (fun z => F*z) (by norm_num : ENNReal.ofReal (64 : ℝ) = 64))
      have hmD : ENNReal.ofReal (((m+1:ℕ):ℝ)*(D*(g:ℝ)^((-1:ℝ)/2))) =
          (((m+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (D*(g:ℝ)^((-1:ℝ)/2))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (9*(L+1))*s^2*64),hF,hmD]
    _ = _ := by congr 1; dsimp only [C]; ring

end WP.V5.Critical.DisjointPants
