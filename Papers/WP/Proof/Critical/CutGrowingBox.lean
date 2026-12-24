import Papers.WP.Proof.Critical.CutUniformBoundedFamilyRate
import Papers.WP.Proof.Critical.CutMarkedFamilyIndex
import Papers.WP.Proof.Critical.MovingEdgeWitnessRate
import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.BoundaryMajorant
import Papers.WP.Proof.RandomGeometry.CutVolumeTransport

/-! Compare growing length boxes for the same physical cut orbits with
the fixed unit box. This retains the cut type and all label restrictions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.Critical

open WP.External WP.V5.CoefficientsVolume WP.V5.CoefficientsVolume.Continuation
open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology Classical

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

private theorem cut_volumeProduct_bounds {n k : ℕ} (D : MulticurveCutData n k)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (hb : ∀ c, 1 ≤ D.boundaryCount c)
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    let V₀ := ∏ c, cuspVolume G (D.genus c) (D.boundaryCount c)
    V₀ ≤ D.volumeProduct G x ∧
      D.volumeProduct G x ≤ Real.exp (∑ i, x i) * V₀ := by
  dsimp only
  have hpos (c : Fin D.components) :=
    actual_cusp_volume_positive P G (D.genus c) (D.boundaryCount c) (hs c) (hb c)
  have hEach (c : Fin D.components) :=
    geometric_boundary_majorant_nonempty P G (D.genus c) (D.boundaryCount c)
      (hs c) (hb c) (D.boundaryLengths x c) (D.boundaryLengths_nonneg x hx c)
  unfold MulticurveCutData.volumeProduct
  constructor
  · apply prod_le_prod₀ (fun c _ => (hpos c).le)
    intro c _
    simpa using (le_div_iff₀ (hpos c)).mp (hEach c).1
  · have hExp : (∏ c : Fin D.components, Real.exp ((∑ j, D.boundaryLengths x c j)/2)) =
        Real.exp (∑ i, x i) := by
      calc
        _ = ∏ c : Fin D.components, ∏ j, Real.exp (D.boundaryLengths x c j/2) := by
          simp_rw [←Real.exp_sum,←sum_div]
        _ = ∏ i : Fin k, Real.exp (x i/2)^2 :=
          D.boundaryLengths_prod_of_zero_eq_one (fun s : ℝ => Real.exp (s/2)) (by simp) x
        _ = _ := by simp_rw [pow_two,←Real.exp_add,add_halves]; rw [←Real.exp_sum]
    calc
      _ ≤ ∏ c : Fin D.components,
          Real.exp ((∑ j, D.boundaryLengths x c j)/2) * cuspVolume G (D.genus c) (D.boundaryCount c) := by
        apply prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
        intro c _
        exact (div_le_iff₀ (hpos c)).mp (hEach c).2.2
      _ = _ := by rw [prod_mul_distrib,hExp]

/-- Actual volume-product bounds for every nonnegative vector of
physical cut lengths, with the same zero-boundary vertex masses. -/
theorem cut_volume_product_bounds {n k : ℕ} (D : MulticurveCutData n k)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (hb : ∀ c, 1 ≤ D.boundaryCount c)
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    let V₀ := ∏ c, cuspVolume G (D.genus c) (D.boundaryCount c)
    V₀ ≤ D.volumeProduct G x ∧
      D.volumeProduct G x ≤ Real.exp (∑ i, x i) * V₀ :=
  cut_volumeProduct_bounds D hs hb x hx

private theorem cut_box_integral_unit_lower (k : ℕ) (V₀ : ℝ) (hV₀ : 0 ≤ V₀)
    (V : (Fin k → ℝ) → ℝ)
    (hV : ∀ x ∈ cutLengthBox k 1, V₀ ≤ V x) :
    ENNReal.ofReal (V₀ * (1/2:ℝ)^(2*k)) ≤
      ∫⁻ x : Fin k → ℝ in {x | ∀ i, 0 ≤ x i},
        cutLengthTest k 1 x * ENNReal.ofReal (V x) * ∏ i, ENNReal.ofReal (x i) := by
  let A : Set (Fin k → ℝ) := Icc (fun _ => 1/2) (fun _ => 1)
  let cone : Set (Fin k → ℝ) := {x | ∀ i, 0 ≤ x i}
  have hA : A ⊆ cone := fun _ hx i => (by norm_num : (0:ℝ) ≤ 1/2).trans (hx.1 i)
  have hVol : volume A = ENNReal.ofReal ((1/2:ℝ)^k) := by
    rw [show A = Icc (fun _ : Fin k => (1/2:ℝ)) (fun _ => 1) from rfl,Real.volume_Icc_pi]
    simp only [show (1:ℝ)-1/2=1/2 by norm_num,prod_const,card_univ,Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by norm_num)]
  calc
    _ = ENNReal.ofReal (V₀ * (1/2:ℝ)^k) * volume A := by
      rw [hVol,←ENNReal.ofReal_mul (by positivity),mul_assoc,←pow_add,←two_mul]
    _ = ∫⁻ _ : Fin k → ℝ in A, ENNReal.ofReal (V₀ * (1/2:ℝ)^k) := by
      rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ∫⁻ x : Fin k → ℝ in A,
        cutLengthTest k 1 x * ENNReal.ofReal (V x) * ∏ i, ENNReal.ofReal (x i) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro x hx
      have hxBox : x ∈ cutLengthBox k 1 := ⟨hA hx,hx.2⟩
      rw [cutLengthTest,indicator_of_mem hxBox,one_mul,ENNReal.ofReal_mul hV₀]
      apply mul_le_mul' (ENNReal.ofReal_le_ofReal (hV x hxBox))
      rw [←ENNReal.ofReal_prod_of_nonneg (fun i _ => hA hx i)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = ∏ _ : Fin k, (1/2:ℝ) := by simp
        _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hx.1 i)
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono hA le_rfl) (fun _ => le_rfl)

include MI in
/-- Uniform growing-box comparison of actual orbit integrals with the
unit-box integral of the same orbit. The symmetry factor is unchanged. -/
theorem cut_orbit_expectation_le_unit_box_mul {g n k : ℕ}
    (hg : 3 ≤ g) (hk : 1 ≤ k) (K : ℕ) (hkK : k ≤ K)
    (o : T.Orbit g n k) (L : ℝ) (hL : 0 ≤ L) :
    (∫⁻ X, T.orbitSum o (cutLengthTest k L) X ∂wpProbability G g n) ≤
      ENNReal.ofReal (Real.exp ((5*K:ℝ)*(L+1))) *
        (∫⁻ X, T.orbitSum o (cutLengthTest k 1) X ∂wpProbability G g n) := by
  let D := T.cut o
  let V₀ := ∏ c : Fin D.components, cuspVolume G (D.genus c) (D.boundaryCount c)
  let J (a : ℝ) := ∫⁻ x : Fin k → ℝ in {x | ∀ i, 0 ≤ x i},
    cutLengthTest k a x * ENNReal.ofReal (D.volumeProduct G x) * ∏ i, ENNReal.ofReal (x i)
  have hV₀ : 0 ≤ V₀ := prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hB (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :=
    cut_volumeProduct_bounds (G := G) D (T.cut_stable o)
      (CutGraphData.boundaryCount_pos D hk (T.cut_connected o)) x hx
  have hLower : ENNReal.ofReal (V₀ * (1/2:ℝ)^(2*k)) ≤ J 1 :=
    cut_box_integral_unit_lower k V₀ hV₀ _ (fun x hx => (hB x hx.1).1)
  have hUpper : J L ≤ ENNReal.ofReal (Real.exp ((k:ℝ)*L)*V₀*L^(2*k)) := by
    apply cut_box_integral_envelope k _ _ hL (by positivity)
    intro x hx
    apply (hB x hx.1).2.trans
    apply mul_le_mul_of_nonneg_right _ hV₀
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ ∑ _ : Fin k, L := sum_le_sum (fun i _ => hx.2 i)
      _ = _ := by simp
  have hEsc : Real.exp ((k:ℝ)*L)*(2*L)^(2*k) ≤ Real.exp ((5*K:ℝ)*(L+1)) := by
    have hpoly : (2*L)^(2*k) ≤ (Real.exp (2*(L+1)))^(2*k) := by
      apply pow_le_pow_left₀ (by positivity) _ _
      linarith [Real.add_one_le_exp (2*(L+1))]
    refine (mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_nat_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hkR : (k:ℝ) ≤ K := by exact_mod_cast hkK
    have hk₀ : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hkR) (show 0 ≤ L+1 by positivity)]
  have hJ : J L ≤ ENNReal.ofReal (Real.exp ((5*K:ℝ)*(L+1))) * J 1 := by
    refine hUpper.trans ?_
    calc
      _ = ENNReal.ofReal ((Real.exp ((k:ℝ)*L)*(2*L)^(2*k))*(V₀*(1/2:ℝ)^(2*k))) := by
        congr 1
        rw [mul_pow]
        calc
          _ = Real.exp ((k:ℝ)*L)*V₀*L^(2*k)*(2^(2*k)*(1/2:ℝ)^(2*k)) := by
            rw [←mul_pow]; norm_num
          _ = _ := by ring
      _ ≤ ENNReal.ofReal (Real.exp ((5*K:ℝ)*(L+1))*(V₀*(1/2:ℝ)^(2*k))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hEsc (by positivity))
      _ ≤ _ := by rw [ENNReal.ofReal_mul (by positivity)]; gcongr
  have hInt (a : ℝ) :
      (∫⁻ X, T.orbitSum o (cutLengthTest k a) X ∂wpProbability G g n) =
        ((G.wpMeasure g n (fun _ => 0) univ)⁻¹ * T.coefficient o) * J a := by
    rw [wpProbability,lintegral_smul_measure,smul_eq_mul,
      MI.orbit_integral o (by unfold Stable; omega)
        (fun h => by have he := congrArg Prod.fst h; simp at he; omega)
        (fun h => by have he := congrArg Prod.fst h; simp at he; omega) _ (cutLengthTest_measurable k a),
      mul_assoc]
  rw [hInt L,hInt 1]
  exact (mul_le_mul' le_rfl hJ).trans_eq (by ac_rfl)



include MI in
/-- The zero-boundary volume mass of this same cut orbit is controlled by
its unit-box integral, including the exact orientation stabilizer factor. -/
theorem cut_orbit_cusp_mass_le_unit_box {g n k : ℕ}
    (hg : 3 ≤ g) (hn : 1 ≤ n) (hk : 1 ≤ k) (o : T.Orbit g n k) :
    T.coefficient o * ENNReal.ofReal
        ((∏ c : Fin (T.cut o).components, cuspVolume G ((T.cut o).genus c)
          ((T.cut o).boundaryCount c))/cuspVolume G g n) ≤
      ENNReal.ofReal ((4:ℝ)^k) *
        (∫⁻ X, T.orbitSum o (cutLengthTest k 1) X ∂wpProbability G g n) := by
  let D := T.cut o
  let V₀ := ∏ c : Fin D.components, cuspVolume G (D.genus c) (D.boundaryCount c)
  let J := ∫⁻ x : Fin k → ℝ in {x | ∀ i, 0 ≤ x i},
    cutLengthTest k 1 x * ENNReal.ofReal (D.volumeProduct G x) * ∏ i, ENNReal.ofReal (x i)
  have hV₀ : 0 ≤ V₀ := prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hLower : ENNReal.ofReal (V₀ * (1/2:ℝ)^(2*k)) ≤ J := by
    apply cut_box_integral_unit_lower k V₀ hV₀
    intro x hx
    exact (cut_volumeProduct_bounds (G := G) D (T.cut_stable o)
      (CutGraphData.boundaryCount_pos D hk (T.cut_connected o)) x hx.1).1
  have hScale : ENNReal.ofReal V₀ ≤ ENNReal.ofReal ((4:ℝ)^k)*J := by
    have hFour : (4:ℝ)^k * (V₀*(1/2:ℝ)^(2*k)) = V₀ := by
      rw [pow_mul]
      have he : (4:ℝ)^k * ((1/2:ℝ)^2)^k = 1 := by rw [←mul_pow]; norm_num
      calc
        _ = V₀*((4:ℝ)^k*((1/2:ℝ)^2)^k) := by ring
        _ = _ := by rw [he,mul_one]
    rw [←hFour,ENNReal.ofReal_mul (by positivity)]
    gcongr
  have hgStable : Stable g n := by unfold Stable; omega
  have hDen : 0 < cuspVolume G g n := actual_cusp_volume_positive P G g n hgStable hn
  have hMeas : G.wpMeasure g n (fun _=>0) univ = ENNReal.ofReal (cuspVolume G g n) :=
    (ENNReal.ofReal_toReal (G.finite_volume g n _ hgStable (by simp))).symm
  have hInt :
      (∫⁻ X, T.orbitSum o (cutLengthTest k 1) X ∂wpProbability G g n) =
        ((G.wpMeasure g n (fun _ => 0) univ)⁻¹ * T.coefficient o) * J := by
    rw [wpProbability,lintegral_smul_measure,smul_eq_mul,
      MI.orbit_integral o hgStable
        (fun h => by have he := congrArg Prod.fst h; simp at he; omega)
        (fun h => by have he := congrArg Prod.fst h; simp at he; omega) _ (cutLengthTest_measurable k 1),
      mul_assoc]
  change T.coefficient o * ENNReal.ofReal (V₀/cuspVolume G g n) ≤ _
  rw [ENNReal.ofReal_div_of_pos hDen,hInt,hMeas,div_eq_mul_inv]
  calc
    _ = ((ENNReal.ofReal (cuspVolume G g n))⁻¹ * T.coefficient o) * ENNReal.ofReal V₀ := by ac_rfl
    _ ≤ ((ENNReal.ofReal (cuspVolume G g n))⁻¹ * T.coefficient o) *
        (ENNReal.ofReal ((4:ℝ)^k)*J) := mul_le_mul' le_rfl hScale
    _ = _ := by ac_rfl

include MI in
private theorem indexed_cut_expectation_le_unit_box_mul {g n k : ℕ}
    {J : Type*} [Countable J] (o : J → T.Orbit g n k)
    (hg : 3 ≤ g) (hk : 1 ≤ k) (K : ℕ) (hkK : k ≤ K)
    (L : ℝ) (hL : 0 ≤ L) :
    (∫⁻ X, ∑' j, T.orbitSum (o j) (cutLengthTest k L) X ∂wpProbability G g n) ≤
      ENNReal.ofReal (Real.exp ((5*K:ℝ)*(L+1))) *
        (∫⁻ X, ∑' j, T.orbitSum (o j) (cutLengthTest k 1) X ∂wpProbability G g n) := by
  have he (b : ℝ) :
      (∫⁻ X, ∑' j, T.orbitSum (o j) (cutLengthTest k b) X ∂wpProbability G g n) =
      ∑' j, ∫⁻ X, T.orbitSum (o j) (cutLengthTest k b) X ∂wpProbability G g n :=
    lintegral_tsum (fun j =>
      (MI.orbitSum_measurable (o j) _ (cutLengthTest_measurable k b)).aemeasurable)
  rw [he L,he 1,←ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun j =>
    cut_orbit_expectation_le_unit_box_mul T MI hg hk K hkK (o j) L hL)

include MI in
/-- All original bounded-complexity, nontrivial physical cuts in a
sublogarithmic box have vanishing expected count. Both connected cut
families of the original Gamma estimate use the same growing factor. -/
theorem bounded_complex_cut_growing_box_tendsto_zero (K : ℕ) (L : ℕ → ℝ)
    (hL : ∀ᶠ g in atTop, 0 ≤ L g)
    (hlog : Tendsto (fun g => L g / Real.log (g:ℝ)) atTop (𝓝 0))
    (n : ℕ → ℕ) (A : ℝ) (hA : 0 < A)
    (hn : ∀ᶠ g in atTop, 1 ≤ n g ∧ (n g : ℝ) ≤ A * Real.sqrt g) :
    Tendsto (fun g => ∫⁻ X, boundedComplexCutFamilyCount T K (L g) X
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hUnit⟩ := critical_boundedComplexCutFamilyCount_half_bounded_sequences
    T MI K 1 zero_le_one A hA
  let D : ℝ := max C (5*K)+1
  have hCD : C ≤ D := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hKD : (5*K:ℝ) ≤ D := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hD : 0 < D := hC.trans_le hCD
  have hZero : Tendsto (fun g : ℕ => (0:ℝ)/Real.log (g:ℝ)) atTop (𝓝 0) := by
    simp only [zero_div]
    exact tendsto_const_nhds
  have hRate := WP.V5.Stage1.MovingEdgeWitnessFactors.moving_edge_witness_error_tendsto_zero
    L (fun _ => 0) (fun _ => 0) D hD (hL.mono (fun _ h => ⟨h,le_rfl,le_rfl⟩)) hlog hZero hZero
  have hRate' := ENNReal.tendsto_ofReal hRate
  simp only [ENNReal.ofReal_zero] at hRate'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRate'
    (Eventually.of_forall (fun _ => bot_le)) ?_
  filter_upwards [hL,hUnit n hn,eventually_ge_atTop (3:ℕ)] with g hLg hUnitg hg
  let E := ENNReal.ofReal (Real.exp ((5*K:ℝ)*(L g+1)))
  have hSum (b : ℝ) :
      (∫⁻ X, boundedComplexCutFamilyCount T K b X ∂wpProbability G g (n g)) =
      ∑ k ∈ Icc 1 K,
        ((∫⁻ X, badCutFamilyCount T k b X ∂wpProbability G g (n g)) +
          ∫⁻ X, markedCutFamilyCount T k b X ∂wpProbability G g (n g)) := by
    unfold boundedComplexCutFamilyCount
    rw [lintegral_finsetSum]
    · exact sum_congr rfl (fun k _ =>
        lintegral_add_left (badCutFamilyCount_measurable T MI k b) _)
    · intro k _
      exact (badCutFamilyCount_measurable T MI k b).add (markedCutFamilyCount_measurable T MI k b)
  have hGrow :
      (∫⁻ X, boundedComplexCutFamilyCount T K (L g) X ∂wpProbability G g (n g)) ≤
        E * ∫⁻ X, boundedComplexCutFamilyCount T K 1 X ∂wpProbability G g (n g) := by
    rw [hSum,hSum,mul_sum]
    apply sum_le_sum
    intro k hk
    have hkb := mem_Icc.mp hk
    rw [mul_add]
    apply add_le_add
    · simp_rw [←badCutOrbitIndex_tsum_eq T]
      exact indexed_cut_expectation_le_unit_box_mul T MI
        (fun j : BadCutOrbitIndex T g (n g) k => j.2.2.2.val.val) hg hkb.1 K hkb.2 _ hLg
    · simp_rw [←markedCutOrbitIndex_tsum_eq T]
      exact indexed_cut_expectation_le_unit_box_mul T MI
        (fun j : MarkedCutOrbitIndex T g (n g) k => j.2.2.2.val.val) hg hkb.1 K hkb.2 _ hLg
  refine hGrow.trans ((mul_le_mul' le_rfl hUnitg).trans ?_)
  dsimp only [E]
  rw [←ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hExp : Real.exp ((5*K:ℝ)*(L g+1)) ≤ Real.exp (D*(L g+(0+0+1)+1)) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ D*(L g+1) := mul_le_mul_of_nonneg_right hKD (by positivity)
      _ ≤ _ := by nlinarith
  have hPoly : 1 ≤ (1+L g+(0+0+1))^D := Real.one_le_rpow (by linarith) hD.le
  have hNon := Real.rpow_nonneg (Nat.cast_nonneg g) (-(1/2:ℝ))
  calc
    _ = (C*Real.exp ((5*K:ℝ)*(L g+1))) * (g:ℝ)^(-(1/2:ℝ)) := by ring
    _ ≤ (D*Real.exp (D*(L g+(0+0+1)+1))) * (g:ℝ)^(-(1/2:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hCD hExp (Real.exp_pos _).le hD.le) hNon
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hNon
      exact le_mul_of_one_le_right (by positivity) hPoly

end WP.Critical
