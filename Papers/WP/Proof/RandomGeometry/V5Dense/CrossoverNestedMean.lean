import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverCapMean
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedPairs
import Papers.WP.Proof.Coefficients.V5CapProductTails.Decay

/-! The actual WP nested-cap estimate at the cubic crossover (P.4). -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal BigOperators
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.Critical WP.External WP.Analysis WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.DenseScales WP.V5.DenseShifts
open WP.V5.Stage1.NestedPlanar WP.V5.Stage1.NestedPlanarOrbits
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading

private theorem crossover_middle_weight_sum (P : PsiTheory) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∀ x ∈ Icc (0:ℝ) xCritical,
      (∑ i ∈ Finset.range n, ((i:ℝ)+2)*generalPlanarTypeWeight P (i+2) x) ≤ B := by
  obtain ⟨_,C,_,hC,hW⟩ := critical_cap_weight_power_bounds P
  let f : ℕ → ℝ := fun i => ((i:ℝ)+1)^(-3/2:ℝ)
  have hf : Summable f := by
    have h := Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ)< -1)
    simpa only [f,Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  have hf₀ (i : ℕ) : 0 ≤ f i := Real.rpow_nonneg (by positivity) _
  let D := ∑' i : ℕ, f i
  have hD : 0 ≤ D := tsum_nonneg hf₀
  refine ⟨2*C*(D+1),by positivity,?_⟩
  intro n x hx
  calc
    _ ≤ ∑ i ∈ Finset.range n, (2*C)*f i := by
      apply Finset.sum_le_sum
      intro i _
      let a := (i:ℝ)+1
      have ha : 0 < a := by dsimp [a]; positivity
      have hScale : a*a^(-5/2:ℝ) = f i := by
        calc
          _ = a^((1:ℝ)+(-5/2)) := by rw [Real.rpow_add ha,Real.rpow_one]
          _ = _ := by dsimp only [f,a]; norm_num
      calc
        _ ≤ (2*a)*(C*a^(-5/2:ℝ)) :=
          mul_le_mul (by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) i])
            ((general_planar_type_weight_le_critical P (i+2) x hx).trans (hW i).2)
            (general_planar_type_weight_nonneg P _ _ hx.1) (by positivity)
        _ = _ := by rw [←hScale]; ring
    _ = (2*C)*(∑ i ∈ Finset.range n, f i) := by rw [Finset.mul_sum]
    _ ≤ (2*C)*D := mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun i _ => hf₀ i)) (by positivity)
    _ ≤ _ := by nlinarith only [hC]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

private def crossoverPathTypeCount (a b : ℕ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  subsetStatistic T pathSkeleton planarVertices (fun _ => 0)
    (rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (cuspNumbers n a b))
    (pantsWindowTest (fun _ => Icc 0 (crossoverCapLength g))) X

/-- Two distinct cap waists below the original length cutoff, with both
planar sides in the original cusp band, ordered outer waist first. -/
def originalCrossoverNestedPathCount (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ j ∈ crossoverCapBand g, ∑ i ∈ Finset.range n,
    if i+j+1 ∈ crossoverCapBand g ∧ i+1+(j+2) ≤ n then
      crossoverPathTypeCount T (i+1) (j+2) X else 0

include MI in
theorem original_crossover_nested_path_count_measurable :
    Measurable (originalCrossoverNestedPathCount T (g:=g) (n:=n)) := by
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro i _
  split_ifs
  · exact subsetStatistic_measurable T _ _ _ _ MI _
      (pantsWindowTest_measurable _ (fun _ => measurableSet_Icc))
  · exact measurable_const

include MI in
private theorem crossover_path_type_mean_upper (hg : 3≤g) (hn : 1≤n)
    (a b : ℕ) (hab : a+b≤n) (hL : 0≤crossoverCapLength g) :
    (∫⁻ X, crossoverPathTypeCount T (g:=g) (n:=n) a b X ∂wpProbability G g n) ≤
      ENNReal.ofReal (Real.exp (2*crossoverCapLength g)*nestedPlanarPrefactor P g n a b*
        ((crossoverCapLength g)^4/4)) := by
  have h := actual_nested_path_window_mean_upper T MI hg hn a b hab
    (fun _ => Icc 0 (crossoverCapLength g)) (fun _ => measurableSet_Icc) (crossoverCapLength g)
    (fun _ => Subset.rfl)
  rw [pants_window_weight_eq_product,Fin.prod_univ_two] at h
  change _ ≤ ENNReal.ofReal (_ * _ * ((∫ x in Icc 0 (crossoverCapLength g), x)*
    (∫ x in Icc 0 (crossoverCapLength g), x))) at h
  rw [physical_length_integral _ hL] at h
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  ring

include MI in
/-- At every large cubic-cut surface, the actual nested path moment is
bounded by a uniform multiple of the same finite one-cap intensity times
the square of the original length cutoff. -/
theorem original_crossover_nested_path_mean_le_intensity (n : ℕ → ℕ) (hn : DenseGrowth n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      (∫⁻ X : G.Moduli g (n g) (fun _ => 0), originalCrossoverNestedPathCount T X
        ∂wpProbability G g (n g)) ≤
      ENNReal.ofReal (C*crossoverCapIntensity P g (n g)*(crossoverCapLength g)^2) := by
  obtain ⟨B,hB,hMiddle⟩ := crossover_middle_weight_sum P
  obtain ⟨A,hA,hPrefactor⟩ := actual_nested_prefactor_upper P
  have hP : 0 < physicalP := by unfold physicalP; positivity
  let C := Real.exp 2*(3*xCritical/physicalP)*B/4
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (mul_pos (mul_pos (Real.exp_pos _)
      (div_pos (mul_pos (by norm_num) critical_x_pos) hP)) hB) (by norm_num)
  refine ⟨C,hC,?_⟩
  obtain ⟨K,hK⟩ := exists_nat_gt (A+2)
  filter_upwards [eventually_ge_atTop (max K 3),(dense_cusps_tendsto n hn).eventually_ge_atTop (max K 2),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1]
    with g hg hng hLg
  have hg₃ : 3≤g := by omega
  have hn₂ : 2≤n g := by omega
  have hgK : (K:ℝ)≤g := by exact_mod_cast (show K≤g by omega)
  have hnK : (K:ℝ)≤n g := by exact_mod_cast (show K≤n g by omega)
  have hSize : A ≤ min (2*(g:ℝ)-1) ((n g-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤n g),Nat.cast_one]
    exact le_min (by linarith) (by linarith)
  let L := crossoverCapLength g
  let x := primitiveSaddleX g (n g)
  let Q := denseQ g (n g)
  have hx := (dense_parameters_positive P g (n g) (by omega) hn₂).1
  have hQ : 0 ≤ Q := (dense_parameters_positive P g (n g) (by omega) hn₂).2.2.1.le
  have hL : 0≤L := Real.rpow_nonneg (zero_le_one.trans hLg) _
  have hL₁ : L≤1 := Real.rpow_le_one_of_one_le_of_nonpos hLg (by norm_num)
  have hExp : Real.exp (2*L) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
  let w (j : ℕ) := generalPlanarTypeWeight P (j+2) x
  let v (i : ℕ) := ((i:ℝ)+2)*w i
  let D := Real.exp 2*(3*xCritical/physicalP)*Q*(L^4/4)
  have hw (j : ℕ) : 0≤w j := general_planar_type_weight_nonneg P _ _ hx.1.le
  have hv (i : ℕ) : 0≤v i := mul_nonneg (by positivity) (hw i)
  have hD : 0≤D := by
    dsimp [D]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (mul_nonneg (by norm_num) critical_x_pos.le) hP.le)) hQ) (by positivity)
  have hFactor : 3*(n g:ℝ)*x^2/(4*physicalP^2) ≤ (3*xCritical/physicalP)*Q := by
    have hExact : 3*(n g:ℝ)*x^2/(4*physicalP^2) = (3*x/physicalP)*Q := by
      dsimp only [Q,x,denseQ,primitivePlanarEffectiveScale]
      rw [←physicalP]
      field_simp [hP.ne']
    rw [hExact]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2.le (by norm_num)) hP.le) hQ
  let F (i j : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :=
    if i+j+1 ∈ crossoverCapBand g ∧ i+1+(j+2) ≤ n g then
      crossoverPathTypeCount T (i+1) (j+2) X else 0
  have hFm (i j : ℕ) : Measurable (F i j) := by
    dsimp only [F]
    split_ifs
    · exact subsetStatistic_measurable T _ _ _ _ MI _
        (pantsWindowTest_measurable _ (fun _ => measurableSet_Icc))
    · exact measurable_const
  have hOne (i j : ℕ) : (∫⁻ X, F i j X ∂wpProbability G g (n g)) ≤
      ENNReal.ofReal (D*(v i*w j)) := by
    dsimp only [F]
    split_ifs with hij
    · have hm := crossover_path_type_mean_upper T MI hg₃ (by omega : 1≤n g)
        (i+1) (j+2) hij.2 hL
      have hp := hPrefactor g (n g) (by omega) hSize (i+1) (j+2) (by omega) (by omega) hij.2
      dsimp only at hp
      have hp' : nestedPlanarPrefactor P g (n g) (i+1) (j+2) ≤
          ((3*xCritical/physicalP)*Q)*(v i*w j) := by
        refine hp.trans ?_
        have h := mul_le_mul_of_nonneg_right hFactor (mul_nonneg (hv i) (hw j))
        dsimp only [v,w,x] at h
        push_cast
        dsimp only [v,w,x]
        convert h using 1
        ring
      refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ (Real.exp 2*(((3*xCritical/physicalP)*Q)*(v i*w j)))*(L^4/4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hExp hp'
            (nested_prefactor_nonneg P g (n g) _ _ (by omega))
            (Real.exp_pos _).le) (by positivity)
        _ = _ := by dsimp [D]; ring
    · simp
  change (∫⁻ X, (∑ j ∈ crossoverCapBand g, ∑ i ∈ Finset.range (n g), F i j X)
    ∂wpProbability G g (n g)) ≤ _
  rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun i _ => hFm i j))]
  simp_rw [lintegral_finsetSum _ (fun i _ => hFm i _)]
  calc
    _ ≤ ∑ j ∈ crossoverCapBand g, ∑ i ∈ Finset.range (n g), ENNReal.ofReal (D*(v i*w j)) :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => hOne i j))
    _ = ENNReal.ofReal (∑ j ∈ crossoverCapBand g, ∑ i ∈ Finset.range (n g), D*(v i*w j)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg
        (fun i _ => mul_nonneg hD (mul_nonneg (hv i) (hw j))))]
      apply Finset.sum_congr rfl
      intro j _
      exact (ENNReal.ofReal_sum_of_nonneg
        (fun i _ => mul_nonneg hD (mul_nonneg (hv i) (hw j)))).symm
    _ ≤ ENNReal.ofReal (D*(B*(∑ j ∈ crossoverCapBand g, w j))) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [←Finset.mul_sum,←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hMiddle (n g) x ⟨hx.1.le,hx.2.le⟩) (hw j)) hD
    _ = ENNReal.ofReal (C*crossoverCapIntensity P g (n g)*(crossoverCapLength g)^2) := by
      apply congrArg ENNReal.ofReal
      unfold crossoverCapIntensity
      change D*(B*(∑ j ∈ crossoverCapBand g, w j)) =
        C*(∑ j ∈ crossoverCapBand g, Q*L^2*w j)*L^2
      rw [←Finset.mul_sum]
      dsimp only [D,C]
      ring

include MI in
/-- The nested path expectation is bounded by the original cap mean times
the squared length cutoff, as required in (P.4). -/
theorem original_crossover_nested_path_mean_le_cap_mean (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      let μ := ∫ X : G.Moduli g (n g) (fun _ => 0), (originalCrossoverCapCount H X : ℝ)
        ∂wpProbability G g (n g)
      (∫⁻ X : G.Moduli g (n g) (fun _ => 0), originalCrossoverNestedPathCount T X
        ∂wpProbability G g (n g)) ≤
      ENNReal.ofReal (C*μ*(crossoverCapLength g)^2) := by
  obtain ⟨C,hC,hN⟩ := original_crossover_nested_path_mean_le_intensity T MI n hn
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hN,original_crossover_cap_count_mean_relative H T MI n hn c hc hCubic
    (1/2) (by norm_num) (by norm_num)] with g hNg hμg
  dsimp only at hμg ⊢
  apply hNg.trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left hμg.1 (show 0≤2*C by positivity)]

/-- The actual primitive waists selected by the two (P.4) cutoffs. -/
def originalCrossoverCaps (X : G.Moduli g n (fun _ => 0)) : Finset (H.Primitive g n X) :=
  (crossoverCapBand g).biUnion fun j => H.shortPlanar X (j+2) (crossoverCapLength g)

theorem original_crossover_caps_card (X : G.Moduli g n (fun _ => 0)) :
    (originalCrossoverCaps (H:=H) X).card = originalCrossoverCapCount H X := by
  classical
  rw [originalCrossoverCaps,Finset.card_biUnion]
  · simp only [originalCrossoverCapCount,H.planarCount_eq_card]
  · intro j _ k _ hjk
    apply Finset.disjoint_left.mpr
    intro γ hj hk
    have h := (H.planarLabels_card γ (j+2) (crossoverCapLength g) hj).symm.trans
      (H.planarLabels_card γ (k+2) (crossoverCapLength g) hk)
    exact hjk (by omega)

/-- Strictly nested selected caps, with the outer waist recorded first. -/
def originalCrossoverNestedPairs (X : G.Moduli g n (fun _ => 0)) :
    Finset (H.Primitive g n X × H.Primitive g n X) :=
  ((originalCrossoverCaps (H:=H) X) ×ˢ (originalCrossoverCaps (H:=H) X)).filter fun q =>
    ∃ S₀ S₁ : Finset (Fin n),
      H.planarSide q.1 = some S₀ ∧ H.planarSide q.2 = some S₁ ∧ S₁ ⊂ S₀

private theorem crossover_cusp_band_path_witness
    (C : CollarGeometry G H T) (hg : 17≤g) (X : G.Moduli g n (fun _ => 0))
    (hδ : crossoverCapLength g < 2*Real.arsinh 1)
    (q : H.Primitive g n X × H.Primitive g n X)
    (hq : q ∈ originalCrossoverNestedPairs (H:=H) X) :
    ∃ (j : ↥(crossoverCapBand g)) (i : Fin n)
      (p : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) (g:=g) (n:=n)),
      (i.val+j.val+1 ∈ crossoverCapBand g ∧ i.val+1+(j.val+2)≤n) ∧
      p ∈ rootedClassSet T pathSkeleton planarVertices (fun _ => 0)
        (cuspNumbers n (i.val+1) (j.val+2)) ∧
      T.orbitMem p.val X (![q.1,q.2]) ∧
      ∀ k, H.length ((![q.1,q.2] : Fin 2 → H.Primitive g n X) k) ∈ Icc 0 (crossoverCapLength g) := by
  obtain ⟨hQ, S₀,S₁,hs₀,hs₁,hproper⟩ := Finset.mem_filter.mp hq
  obtain ⟨h₀,h₁⟩ := Finset.mem_product.mp hQ
  obtain ⟨j₀,hj₀,hγ₀⟩ := Finset.mem_biUnion.mp h₀
  obtain ⟨j₁,hj₁,hγ₁⟩ := Finset.mem_biUnion.mp h₁
  obtain ⟨hL₀,A₀,hA₀,hc₀⟩ := (H.mem_shortPlanar X (j₀+2) (crossoverCapLength g) q.1).mp hγ₀
  obtain ⟨hL₁,A₁,hA₁,hc₁⟩ := (H.mem_shortPlanar X (j₁+2) (crossoverCapLength g) q.2).mp hγ₁
  have hCard₀ : S₀.card = j₀+2 := (congrArg Finset.card (Option.some.inj (hs₀.symm.trans hA₀))).trans hc₀
  have hCard₁ : S₁.card = j₁+2 := (congrArg Finset.card (Option.some.inj (hs₁.symm.trans hA₁))).trans hc₁
  have hne : q.1 ≠ q.2 := by
    intro h
    rw [h,hs₁] at hs₀
    exact (ne_of_lt hproper) (Option.some.inj hs₀)
  let γ : Fin 2 → H.Primitive g n X := ![q.1,q.2]
  have hi : Function.Injective γ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [γ]
  have hs : ∀ i, H.simple (γ i) := by
    intro i
    fin_cases i
    · exact H.planar_simple _ _ hs₀
    · exact H.planar_simple _ _ hs₁
  have hL : ∀ i, H.length (γ i) ≤ crossoverCapLength g := by
    intro i
    fin_cases i
    · exact hL₀
    · exact hL₁
  have hd : ∀ i j, i≠j → T.disjoint (γ i) (γ j) := by
    intro i j hij
    exact C.shortSimple_disjoint _ _ (hi.ne hij) (hs i) (hs j)
      ((hL i).trans_lt hδ) ((hL j).trans_lt hδ)
  obtain ⟨o,ho,_⟩ := T.orbit_partition X γ hi hs hd
  have hp₀ : (T.cut o).PlanarSide 0 S₀ := (T.planarSide_iff o X γ ho (by omega) 0 S₀).mp hs₀
  have hp₁ : (T.cut o).PlanarSide 1 S₁ := (T.planarSide_iff o X γ ho (by omega) 1 S₁).mp hs₁
  obtain ⟨F,hr,hinner,houter⟩ := WP.V5.Stage1.NestedPlanarRecognition.nested_planar_cut_realization
    (T.cut o) (by omega) (T.cut_connected o) (T.cut_euler o) S₀ S₁ hp₀ hp₁ hproper
      (Finset.card_pos.mp (by omega))
  let a := cutCuspHistogram F.cusps 1
  let b := cutCuspHistogram F.cusps 2
  change b = S₁.card at hinner
  change a+b = S₀.card at houter
  obtain ⟨ha,hb,hab⟩ := realized_path_cusp_ranges T o F hr
  change 1≤a at ha
  change 2≤b at hb
  change a+b≤n at hab
  let i : Fin n := ⟨a-1,by omega⟩
  have hi' : i.val+1=a := by dsimp [i]; omega
  have hj' : j₁+2=b := by omega
  have hIndices : i.val+j₁+1=j₀ := by omega
  refine ⟨⟨j₁,hj₁⟩,i,⟨o,F,hr⟩,⟨?_,?_⟩,?_,ho,fun k => ⟨(H.length_pos _).le,hL k⟩⟩
  · simpa only [hIndices] using hj₀
  · simpa only [hi',hj'] using hab
  · simpa only [hi',hj'] using realized_path_class_membership T hg o F hr

/-- Every distinct physical nested pair in the original cubic band contributes
to the same measurable WP path statistic. -/
theorem original_crossover_nested_pairs_card_le_path_count
    (C : CollarGeometry G H T) (hg : 17≤g) (X : G.Moduli g n (fun _ => 0))
    (hδ : crossoverCapLength g < 2*Real.arsinh 1) :
    ((originalCrossoverNestedPairs (H:=H) X).card : ℝ≥0∞) ≤ originalCrossoverNestedPathCount T X := by
  classical
  let s := originalCrossoverNestedPairs (H:=H) X
  let J := ↥(crossoverCapBand g)
  let classes (j : J) (i : Fin n) :=
    rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (g:=g) (n:=n)
      (cuspNumbers n (i.val+1) (j.val+2))
  let Ω := Σ j : J, Σ i : Fin n, Σ p : ↥(classes j i),
    {γ : Fin 2 → H.Primitive g n X // T.orbitMem p.val.val X γ}
  let weight (u : Ω) : ℝ≥0∞ := if u.2.1.val+u.1.val+1 ∈ crossoverCapBand g ∧
      u.2.1.val+1+(u.1.val+2)≤n then
    pantsWindowTest (fun _ => Icc 0 (crossoverCapLength g)) (fun k => H.length (u.2.2.2.val k)) else 0
  have hWitness (q : ↥s) : ∃ u : Ω,
      u.2.2.2.val = (![q.val.1,q.val.2] : Fin 2 → H.Primitive g n X) ∧ weight u = 1 := by
    obtain ⟨j,i,p,hType,hp,ho,hL⟩ := crossover_cusp_band_path_witness T C hg X hδ q.val q.property
    exact ⟨⟨j,i,⟨p,hp⟩,⟨![q.val.1,q.val.2],ho⟩⟩,rfl,by
      dsimp only [weight]
      rw [ite_eq_left hType]
      exact ite_eq_left hL⟩
  choose f hf hUnit using hWitness
  have hInjective : Function.Injective f := by
    intro q q' he
    have h := (hf q).symm.trans ((congrArg (fun u : Ω => u.2.2.2.val) he).trans (hf q'))
    exact Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1))
  have hTypeSum (j : J) (i : Fin n) :
      (∑' q : Σ p : ↥(classes j i),
        {γ : Fin 2 → H.Primitive g n X // T.orbitMem p.val.val X γ}, weight ⟨j,i,q⟩) =
      if i.val+j.val+1 ∈ crossoverCapBand g ∧ i.val+1+(j.val+2)≤n then
        crossoverPathTypeCount T (i.val+1) (j.val+2) X else 0 := by
    rw [ENNReal.tsum_sigma',tsum_fintype]
    split_ifs with hp
    · simp only [weight,ite_eq_left hp]
      let f (p : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) (g:=g) (n:=n)) : ℝ≥0∞ :=
        T.orbitSum p.val (pantsWindowTest (fun _ => Icc 0 (crossoverCapLength g))) X
      change (∑ p : ↥(classes j i), f p.val) = ∑ p ∈ classes j i, f p
      exact Finset.sum_coe_sort (classes j i) f
    · simp [weight,hp]
  calc
    (s.card:ℝ≥0∞) = ∑' _ : ↥s, (1:ℝ≥0∞) := by simp [tsum_fintype]
    _ = ∑' q : ↥s, weight (f q) := by simp only [hUnit]
    _ ≤ ∑' u : Ω, weight u := ENNReal.tsum_comp_le_tsum_of_injective hInjective weight
    _ = _ := by
      unfold Ω originalCrossoverNestedPathCount
      rw [ENNReal.tsum_sigma',tsum_fintype]
      conv_rhs => rw [←Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      intro j _
      rw [ENNReal.tsum_sigma',tsum_fintype]
      simp_rw [hTypeSum]
      exact Fin.sum_univ_eq_sum_range (fun i : ℕ => if i+j.val+1 ∈ crossoverCapBand g ∧
          i+1+(j.val+2)≤n then crossoverPathTypeCount T (i+1) (j.val+2) X else 0) n

private theorem crossover_length_tendsto_zero : Tendsto crossoverCapLength atTop (𝓝 0) := by
  change Tendsto (fun g : ℕ => Real.rpow (Real.log (g:ℝ)) (-1/2)) atTop (𝓝 0)
  simpa only [Function.comp_def,Real.rpow_eq_pow,neg_div] using
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

include MI in
/-- The actual nested pair count in (P.4) satisfies `E N ≤ C μ L²` on
the same unnormalized observation window, with no extra geometric input
other than the registered collar theorem. -/
theorem original_crossover_nested_pairs_mean_upper (C₀ : CollarGeometry G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      let μ := ∫ X : G.Moduli g (n g) (fun _ => 0), (originalCrossoverCapCount H X : ℝ)
        ∂wpProbability G g (n g)
      (∫⁻ X : G.Moduli g (n g) (fun _ => 0), ((originalCrossoverNestedPairs (H:=H) X).card:ℝ≥0∞)
        ∂wpProbability G g (n g)) ≤ ENNReal.ofReal (C*μ*(crossoverCapLength g)^2) := by
  obtain ⟨C,hC,hBound⟩ := original_crossover_nested_path_mean_le_cap_mean T MI n hn c hc hCubic
  have hδ : 0 < 2*Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)
  refine ⟨C,hC,?_⟩
  filter_upwards [hBound,eventually_ge_atTop (17:ℕ),crossover_length_tendsto_zero.eventually_lt_const hδ] with g hg hG hδg
  exact (lintegral_mono (fun X => original_crossover_nested_pairs_card_le_path_count T C₀ hG X hδg)).trans hg

include MI in
/-- The actual nested-pair error in (P.4) is (o(μ)). -/
theorem original_crossover_nested_pairs_mean_normalized_zero (C₀ : CollarGeometry G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c)) :
    Tendsto (fun g =>
      (∫⁻ X : G.Moduli g (n g) (fun _ => 0), ((originalCrossoverNestedPairs (H:=H) X).card:ℝ≥0∞)
        ∂wpProbability G g (n g)).toReal /
      (∫ X : G.Moduli g (n g) (fun _ => 0), (originalCrossoverCapCount H X : ℝ)
        ∂wpProbability G g (n g))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hBound⟩ := original_crossover_nested_pairs_mean_upper T MI C₀ n hn c hc hCubic
  have hμ := original_crossover_cap_count_mean_tendsto_atTop H T MI n hn c hc hCubic
  have hTop : Tendsto (fun g => C*(crossoverCapLength g)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] using
      (crossover_length_tendsto_zero.pow 2).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop
  · filter_upwards [hμ.eventually_ge_atTop 0] with g hg
    exact div_nonneg ENNReal.toReal_nonneg hg
  · filter_upwards [hμ.eventually_gt_atTop 0,hBound] with g hg hB
    dsimp only at hB
    apply (div_le_iff₀ hg).mpr
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    nlinarith only [h]

end WP.V5.DenseCapCount
