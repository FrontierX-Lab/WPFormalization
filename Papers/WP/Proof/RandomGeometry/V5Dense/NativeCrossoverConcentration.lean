import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverFactorial
import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverSecondMoment
import Papers.WP.Proof.RandomGeometry.ShortCurveTopologicalBound
import Papers.WP.Proof.Local.ActualSourceCuspLabels

/-! The first and second moment argument on the finite physical cap
catalogue used for the actual opening and the P.2 trials. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal Topology
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicThin WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
local notation "L" => crossoverCapLength g

/-- The entire native catalogue is one real short finite disjoint cut.
The topological bound uses its own component stability and Euler formula. -/
theorem native_crossover_cap_count_le (hg : 1 ≤ g) (hL : L < 2*epsilon)
    (X : G.Moduli g n (fun _=>0)) :
    Fintype.card (NativeCrossoverCandidates A hc T β X) ≤ 3*g+n-3 := by
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  let h := hc g n X
  let C := NativeCrossoverCandidates A hc T β X
  let e := Fintype.equivFin C
  let σ := nativeCrossoverWindow A hc T β X hg hL e.symm e.symm.injective
  let κ := nativeTuple B h l σ
  let hs := nativeTuple_simple B h l σ
  let hi := nativeTuple_injective B h l σ
  let hd := nativeTuple_disjoint B h l σ
  let D := descriptor B h l (β X) σ
  have hE := WP.V5.Stage1.OriginalMarkedCut.cut_euler B h l κ hi hs hd (β X)
    (A.topology g n X).2 (A.cusped g n X)
  rw [(A.topology g n X).1] at hE
  exact D.edges_le (WP.V5.Stage1.OriginalMarkedCut.cut_stable B h l κ hi hs hd (β X)) hE

variable {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T) (C₀ : CollarGeometry G H T)
local notation "z" X:max => (Fintype.card (NativeCrossoverCandidates A hc T β X):ℝ)

include MI Slices in
private theorem native_crossover_count_l2 (hg : WP.Stable g n) (hg₁ : 1 ≤ g)
    (hLabels : SourceLabelsAgree A hc β W₀ hg) (h11 : (g,n) ≠ (1,1))
    (h20 : (g,n) ≠ (2,0)) (hL : L < 2*epsilon) :
    MemLp (fun X => z X) 2 (wpProbability G g n) := by
  let := wpProbability_isFinite G g n
  have hm := (native_crossover_cap_count_mean_eq A hc T β W₀ Slices MI hg hg₁ hLabels h11 h20).1
  have hm' : Measurable (fun X => z X) := by simpa only [ENNReal.toReal_natCast] using hm.ennreal_toReal
  apply MemLp.of_bound hm'.aestronglyMeasurable ((3*g+n-3 : ℕ):ℝ)
  filter_upwards [] with X
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast native_crossover_cap_count_le A hc T β hg₁ hL X

include MI Slices C₀ in
private theorem native_crossover_cap_real_mean_eq (hg : WP.Stable g n) (hg₁ : 1 ≤ g)
    (hLabels : SourceLabelsAgree A hc β W₀ hg) (h11 : (g,n) ≠ (1,1))
    (h20 : (g,n) ≠ (2,0)) (hL : L < 2*epsilon) (hL₀ : L < 2*Real.arsinh 1) :
    (∫ X, z X ∂wpProbability G g n) =
      ∫ X, (originalCrossoverCapCount H X:ℝ) ∂wpProbability G g n := by
  have hX := native_crossover_count_l2 A hc T β W₀ Slices MI hg hg₁ hLabels h11 h20 hL
  have hOld := original_crossover_cap_count_memLp T C₀ hL₀ (g:=g) (n:=n) 2
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => Nat.cast_nonneg _)) hX.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => Nat.cast_nonneg _)) hOld.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  exact congrArg ENNReal.toReal
    (native_crossover_cap_count_mean_eq A hc T β W₀ Slices MI hg hg₁ hLabels h11 h20).2

include MI Slices C₀ in
/-- The actual ordered star count has the finite real P.4 disjoint mean. -/
theorem native_crossover_disjoint_lintegral_toReal_eq (hg : WP.Stable g n) (hg₁ : 1≤g)
    (hLabels : SourceLabelsAgree A hc β W₀ hg) (h11 : (g,n) ≠ (1,1))
    (h20 : (g,n) ≠ (2,0)) (hL₀ : L < 2*Real.arsinh 1) :
    let D (X : G.Moduli g n (fun _=>0)) :=
      (Fintype.card (NativeCrossoverDisjointCandidates A hc T β X):ℝ≥0∞)
    Measurable D ∧ (∫⁻ X, D X ∂wpProbability G g n) ≠ ⊤ ∧
      (∫⁻ X, D X ∂wpProbability G g n).toReal = originalCrossoverDisjointOrbitMean T g n := by
  intro D
  let M := G.Moduli g n (fun _ => 0)
  let μ := wpProbability G g n
  let : IsFiniteMeasure μ := wpProbability_isFinite G g n
  let J := Fin 2 → ↥(crossoverCapBand g)
  let k (j : J) (i : Fin 2) := (j i).val+2
  let I : Fin 2 → Set ℝ := fun _ => Ioc 0 L
  let d (j : J) (X : M) := generalPlanarStarWindowSum T g n 2 (k j) (pantsWindowTest I) X
  obtain ⟨hmD,hD⟩ := native_crossover_disjoint_count_mean_eq A hc T β W₀ Slices MI hg hLabels h11 h20
  change Measurable D at hmD
  change (∫⁻ X, D X ∂μ) = ∫⁻ X, (∑ j : J, d j X) ∂μ at hD
  have hdPoint (j : J) (X : M) : d j X ≠ ⊤ := by
    apply ne_top_of_le_ne_top (by simp : (generalPlanarWindowCount H X (k j) L I:ℝ≥0∞) ≠ ⊤)
    exact generalPlanar_star_le_count H T C₀ hg₁ X (k j) L hL₀ I (fun _ => Ioc_subset_Icc_self)
  have hdMeas (j : J) : Measurable (d j) := generalPlanarStarWindowSum_measurable H T MI _ _
    (fun _ => measurableSet_Ioc)
  have hdInt (j : J) : Integrable (fun X => (d j X).toReal) μ :=
    memLp_one_iff_integrable.mp (generalPlanarStarWindowSum_memLp H T C₀ MI hg₁ (k j)
      L hL₀ I (fun _ => measurableSet_Ioc) (fun _ => Ioc_subset_Icc_self) μ 1)
  have hdFinite (j : J) : (∫⁻ X, d j X ∂μ) ≠ ⊤ := by
    have h := (hdInt j).2
    have h' : (∫⁻ X, ENNReal.ofReal ‖(d j X).toReal‖ ∂μ) < ⊤ := by
      simpa only [hasFiniteIntegral_iff_norm] using h
    simpa only [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hdPoint j _)] using h'.ne
  rw [lintegral_finsetSum _ (fun j _ => hdMeas j)] at hD
  have hdTop : (∫⁻ X, D X ∂μ) ≠ ⊤ :=
    hD ▸ ENNReal.sum_ne_top.mpr (fun j _ => hdFinite j)
  refine ⟨hmD,hdTop,?_⟩
  rw [hD,ENNReal.toReal_sum (fun j _ => hdFinite j)]
  rfl

include MI Slices C₀ in
private theorem native_crossover_factorial_integral_le (hg : WP.Stable g n) (hg₁ : 17 ≤ g)
    (hLabels : SourceLabelsAgree A hc β W₀ hg) (h11 : (g,n) ≠ (1,1))
    (h20 : (g,n) ≠ (2,0)) (hL : L < 2*epsilon) (hL₀ : L < 2*Real.arsinh 1)
    (hNFinite : (∫⁻ X, originalCrossoverNestedPathCount T X ∂wpProbability G g n) ≠ ⊤) :
    (∫ X, z X * (z X - 1) ∂wpProbability G g n) ≤
      originalCrossoverDisjointOrbitMean T g n +
        2 * (∫⁻ X, originalCrossoverNestedPathCount T X ∂wpProbability G g n).toReal := by
  let M := G.Moduli g n (fun _ => 0)
  let μ := wpProbability G g n
  let : IsFiniteMeasure μ := wpProbability_isFinite G g n
  let D (X : M) := (Fintype.card (NativeCrossoverDisjointCandidates A hc T β X):ℝ≥0∞)
  let N (X : M) := (Fintype.card (NativeCrossoverNestedCandidates A hc T β X):ℝ≥0∞)
  obtain ⟨hmD,hdTop,hD⟩ := native_crossover_disjoint_lintegral_toReal_eq A hc T β W₀ Slices MI C₀
    hg (by omega) hLabels h11 h20 hL₀
  obtain ⟨hmN,hN⟩ := native_crossover_nested_count_mean_eq A hc T β W₀ Slices MI hg hLabels h11 h20
  change Measurable D at hmD
  change Measurable N at hmN
  change (∫⁻ X, N X ∂μ) = ∫⁻ X, originalCrossoverNestedPathCount T X ∂μ at hN
  have hnTop : (∫⁻ X, N X ∂μ) ≠ ⊤ := hN ▸ hNFinite
  have hRight : (∫⁻ X, (D X + 2*N X) ∂μ) =
      (∫⁻ X, D X ∂μ) + 2 * ∫⁻ X, N X ∂μ := by
    rw [lintegral_add_left hmD,lintegral_const_mul _ hmN]
  have hRightTop : (∫⁻ X, (D X + 2*N X) ∂μ) ≠ ⊤ := by
    rw [hRight]
    exact ENNReal.add_ne_top.mpr ⟨hdTop, ENNReal.mul_ne_top (by norm_num) hnTop⟩
  have hNat (k : ℕ) : ((k * (k-1):ℕ):ℝ) = (k:ℝ)*((k:ℝ)-1) := by
    by_cases h : k=0
    · simp [h]
    · rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
  let F (X : M) := Fintype.card (NativeCrossoverCandidates A hc T β X)
  have hEq (X : M) : z X * (z X - 1) = ((F X * (F X-1):ℕ):ℝ) := (hNat (F X)).symm
  have hX := native_crossover_count_l2 A hc T β W₀ Slices MI hg (by omega) hLabels h11 h20 hL
  have hmF : AEStronglyMeasurable (fun X : M => z X * (z X - 1)) μ :=
    hX.aestronglyMeasurable.mul (hX.aestronglyMeasurable.sub aestronglyMeasurable_const)
  have hnF : ∀ᵐ X ∂μ, 0 ≤ z X * (z X - 1) :=
    ae_of_all _ (fun X => (hEq X).symm ▸ Nat.cast_nonneg _)
  rw [integral_eq_lintegral_of_nonneg_ae hnF hmF]
  simp_rw [hEq,ENNReal.ofReal_natCast]
  calc
    _ ≤ (∫⁻ X, (D X + 2*N X) ∂μ).toReal := by
      apply ENNReal.toReal_mono hRightTop (lintegral_mono ?_)
      intro X
      have h := native_crossover_factorial_le A hc T β X hg₁ hL
      have h' : ((F X * (F X-1):ℕ):ℝ≥0∞) ≤
          ((Fintype.card (NativeCrossoverDisjointCandidates A hc T β X) +
            2 * Fintype.card (NativeCrossoverNestedCandidates A hc T β X):ℕ):ℝ≥0∞) := by
        exact_mod_cast h
      simpa only [D,N,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h'
    _ = _ := by
      rw [hRight,ENNReal.toReal_add hdTop (ENNReal.mul_ne_top (by norm_num) hnTop),
        ENNReal.toReal_mul,ENNReal.toReal_ofNat,hN,hD]

section CubicLimit

variable (n : ℕ → ℕ)
  (labels : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
    ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)

include Slices MI C₀ in
private theorem native_crossover_cap_moments (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (labels g) W₀ hs) :
    let m g := ∫ X, (originalCrossoverCapCount H X:ℝ) ∂wpProbability G g (n g)
    let μ g := wpProbability G g (n g)
    let Z g (X : G.Moduli g (n g) (fun _=>0)) :=
      (Fintype.card (NativeCrossoverCandidates A hc T (labels g) X):ℝ)
    (∀ᶠ g in atTop, IsProbabilityMeasure (μ g)) ∧
    (∀ᶠ g in atTop, MemLp (Z g) 2 (μ g)) ∧ Tendsto m atTop atTop ∧
    Tendsto (fun g => (∫ X, Z g X ∂μ g)/m g) atTop (𝓝 1) ∧
    Tendsto (fun g => (∫ X, Z g X*(Z g X-1) ∂μ g)/(m g)^2) atTop (𝓝 1) := by
  intro m μ Z
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  have hδ : (0:ℝ) < 2*epsilon := by norm_num [epsilon]
  have hδ₀ : (0:ℝ) < 2*Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)
  have hReady : ∀ᶠ g in atTop, 17≤g ∧ 2≤n g ∧
      crossoverCapLength g < 2*epsilon ∧ crossoverCapLength g < 2*Real.arsinh 1 := by
    filter_upwards [eventually_ge_atTop (17:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2,
      crossover_cap_length_tendsto_zero.eventually_lt_const hδ,
      crossover_cap_length_tendsto_zero.eventually_lt_const hδ₀] with g hg hng hL hL₀
    exact ⟨hg,hng,hL,hL₀⟩
  have hs (g : ℕ) (hg : 17≤g) : WP.Stable g (n g) := by unfold WP.Stable; omega
  have h11 (g : ℕ) (hg : 17≤g) : (g,n g) ≠ (1,1) := fun h => by have := congrArg Prod.fst h; omega
  have h20 (g : ℕ) (hg : 17≤g) : (g,n g) ≠ (2,0) := fun h => by have := congrArg Prod.fst h; omega
  have hX : ∀ᶠ g in atTop, MemLp (Z g) 2 (μ g) := by
    filter_upwards [hReady] with g hg
    exact native_crossover_count_l2 A hc T (labels g) W₀ Slices MI (hs g hg.1) (by omega)
      (hLabels g _) (h11 g hg.1) (h20 g hg.1) hg.2.2.1
  have hMeanEq : ∀ᶠ g in atTop, (∫ X, Z g X ∂μ g) = m g := by
    filter_upwards [hReady] with g hg
    exact native_crossover_cap_real_mean_eq A hc T (labels g) W₀ Slices MI C₀
      (hs g hg.1) (by omega) (hLabels g _) (h11 g hg.1) (h20 g hg.1) hg.2.2.1 hg.2.2.2
  have hm : Tendsto m atTop atTop :=
    original_crossover_cap_count_mean_tendsto_atTop H T MI n hn c hcubic₀ hcubic
  have hMean : Tendsto (fun g => (∫ X, Z g X ∂μ g)/m g) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hMeanEq,hm.eventually_gt_atTop 0] with g hg hm₀
    rw [hg,div_self hm₀.ne']
  have hFactorial :
      Tendsto (fun g => (∫ X, Z g X*(Z g X-1) ∂μ g)/(m g)^2) atTop (𝓝 1) := by
    obtain ⟨C,hC,hN⟩ := original_crossover_nested_path_mean_le_cap_mean T MI n hn c hcubic₀ hcubic
    let R g := originalCrossoverDisjointOrbitMean T g (n g)/(m g)^2 +
      (2*C*(crossoverCapLength g)^2)*(m g)⁻¹
    have hR₁ := original_crossover_disjoint_orbit_mean_normalized T MI n hn c hcubic₀ hcubic
    have hInv : Tendsto (fun g => (m g)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hm
    have hR₂ : Tendsto (fun g => 2*C*(crossoverCapLength g)^2) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] using
        (crossover_cap_length_tendsto_zero.pow 2).const_mul (2*C)
    have hR : Tendsto R atTop (𝓝 1) := by
      simpa only [mul_zero,add_zero,R] using hR₁.add (hR₂.mul hInv)
    have hLower : Tendsto (fun g => 1-(m g)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hInv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hR
    · filter_upwards [hprob,hX,hMeanEq,hm.eventually_gt_atTop 0] with g hp hXg hmg hPos
      let : IsProbabilityMeasure (μ g) := hp
      have he := normalized_square_integral (μ g) (Z g) hXg (m g)
      have hA : m g / (m g)^2 = (m g)⁻¹ := by field_simp [hPos.ne']
      have hB : 2 * m g / m g = 2 := by field_simp [hPos.ne']
      rw [hmg,hA,hB] at he
      have hi : 0 ≤ ∫ X, (Z g X/m g-1)^2 ∂μ g := integral_nonneg (fun _ => sq_nonneg _)
      linarith only [hi,he]
    · filter_upwards [hReady,hN,hm.eventually_gt_atTop 0] with g hg hNg hPos
      dsimp only at hNg
      let N := (∫⁻ X, originalCrossoverNestedPathCount T X ∂μ g).toReal
      have hFin : (∫⁻ X, originalCrossoverNestedPathCount T X ∂μ g) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNg
      have hN' : N ≤ C*m g*(crossoverCapLength g)^2 := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNg
        change N ≤ (ENNReal.ofReal (C*m g*(crossoverCapLength g)^2)).toReal at h
        rwa [ENNReal.toReal_ofReal (by positivity)] at h
      have hF := native_crossover_factorial_integral_le A hc T (labels g) W₀ Slices MI C₀
        (hs g hg.1) hg.1 (hLabels g _) (h11 g hg.1) (h20 g hg.1) hg.2.2.1 hg.2.2.2 hFin
      calc
        _ ≤ (originalCrossoverDisjointOrbitMean T g (n g)+2*N)/(m g)^2 :=
          div_le_div_of_nonneg_right hF (sq_nonneg _)
        _ ≤ (originalCrossoverDisjointOrbitMean T g (n g)+2*(C*m g*(crossoverCapLength g)^2))/(m g)^2 :=
          div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hN' (show (0:ℝ) ≤ 2 by norm_num)))
            (sq_nonneg _)
        _ = R g := by dsimp only [R]; field_simp [hPos.ne']
  exact ⟨hprob,hX,hm,hMean,hFactorial⟩

include Slices MI C₀ in
/-- The native cap count on the original cubic band concentrates around
the original one-cap expectation. Both variables refer to the same WP
sequence; no identification of independent old and native markings is used. -/
theorem native_crossover_cap_count_concentration (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (labels g) W₀ hs) :
    let m g := ∫ X, (originalCrossoverCapCount H X:ℝ) ∂wpProbability G g (n g)
    ∀ ε : ℝ, 0<ε →
      Tendsto (fun g => (wpProbability G g (n g)).real
        {X | ε ≤ |(Fintype.card (NativeCrossoverCandidates A hc T (labels g) X):ℝ)/m g - 1|})
        atTop (𝓝 0) := by
  intro m
  obtain ⟨hprob,hX,hm,hMean,hFactorial⟩ :=
    native_crossover_cap_moments A hc T W₀ Slices MI C₀ n labels hn c hcubic₀ hcubic hLabels
  exact first_second_factorial_concentration_of_eventually (fun g => wpProbability G g (n g)) hprob
    (fun g X => (Fintype.card (NativeCrossoverCandidates A hc T (labels g) X):ℝ))
    hX m hm hMean hFactorial

include Slices MI C₀ in
/-- The actual native second factorial moment is asymptotic to the square
of the original P.4 mean on the same sampled surfaces. -/
theorem native_crossover_second_factorial_normalized (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (labels g) W₀ hs) :
    let m g := ∫ X, (originalCrossoverCapCount H X:ℝ) ∂wpProbability G g (n g)
    let Z g (X : G.Moduli g (n g) (fun _=>0)) :=
      (Fintype.card (NativeCrossoverCandidates A hc T (labels g) X):ℝ)
    Tendsto (fun g => (∫ X, Z g X*(Z g X-1) ∂wpProbability G g (n g))/(m g)^2) atTop (𝓝 1) :=
  (native_crossover_cap_moments A hc T W₀ Slices MI C₀ n labels hn c hcubic₀ hcubic hLabels).2.2.2.2

include Slices MI C₀ in
/-- The native one-cap expectation is asymptotic to the precise P.4
intensity with its original cusp band and physical length cutoff. -/
theorem native_crossover_cap_mean_normalized (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (labels g) W₀ hs) :
    let Z g (X : G.Moduli g (n g) (fun _=>0)) :=
      (Fintype.card (NativeCrossoverCandidates A hc T (labels g) X):ℝ)
    Tendsto (fun g => (∫ X, Z g X ∂wpProbability G g (n g))/crossoverCapIntensity P g (n g))
      atTop (𝓝 1) := by
  intro Z
  apply (original_crossover_cap_count_mean_normalized T MI n hn c hcubic₀ hcubic).congr'
  have hδ : (0:ℝ) < 2*epsilon := by norm_num [epsilon]
  have hδ₀ : (0:ℝ) < 2*Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)
  filter_upwards [eventually_ge_atTop (3:ℕ),crossover_cap_length_tendsto_zero.eventually_lt_const hδ,
    crossover_cap_length_tendsto_zero.eventually_lt_const hδ₀] with g hg hL hL₀
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  have h11 : (g,n g) ≠ (1,1) := fun h => by have := congrArg Prod.fst h; omega
  have h20 : (g,n g) ≠ (2,0) := fun h => by have := congrArg Prod.fst h; omega
  change _ = (∫ X, (Fintype.card (NativeCrossoverCandidates A hc T (labels g) X):ℝ)
    ∂wpProbability G g (n g))/crossoverCapIntensity P g (n g)
  rw [native_crossover_cap_real_mean_eq A hc T (labels g) W₀ Slices MI C₀
    hs (by omega) (hLabels g hs) h11 h20 hL hL₀]

variable (sourceLabels : ∀ g, ∀ X : G.Moduli g (n g) (fun _ => 0), Fin (n g) ≃
  ParabolicCuspClass (chosenAmbientWPLift W₀ g (n g) X).group)

include Slices MI C₀ in
/-- The exact native ordered disjoint count has the P.4 asymptotic
(expectation divided by the squared one-cap mean tends to one). -/
theorem native_crossover_disjoint_mean_normalized (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)),
      WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W₀
        (chosenAmbientWPLift W₀ g (n g)) (sourceLabels g) hs) :
    let m g := ∫ X, (originalCrossoverCapCount H X:ℝ) ∂wpProbability G g (n g)
    let D g (X : G.Moduli g (n g) (fun _=>0)) :=
      (Fintype.card (NativeCrossoverDisjointCandidatesAtLift A hc T X
        (chosenAmbientWPLift W₀ g (n g) X) (sourceLabels g X)):ℝ≥0∞)
    Tendsto (fun g => (∫⁻ X, D g X ∂wpProbability G g (n g)).toReal/(m g)^2) atTop (𝓝 1) := by
  intro m D
  apply (original_crossover_disjoint_orbit_mean_normalized T MI n hn c hcubic₀ hcubic).congr'
  have hδ₀ : (0:ℝ) < 2*Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)
  filter_upwards [eventually_ge_atTop (3:ℕ),crossover_cap_length_tendsto_zero.eventually_lt_const hδ₀]
    with g hg hL
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  have h11 : (g,n g) ≠ (1,1) := fun h => by have := congrArg Prod.fst h; omega
  have h20 : (g,n g) ≠ (2,0) := fun h => by have := congrArg Prod.fst h; omega
  have hEq := (native_crossover_disjoint_lintegral_toReal_eq A hc T (sourceLabels g) W₀ Slices MI C₀
    hs (by omega) (hLabels g hs) h11 h20 hL).2.2
  exact congrArg (fun mass : ℝ => mass / (m g)^2) hEq.symm

include Slices MI in
/-- The actual outer--inner path catalogue obeys the paper's uniform
nested-error bound using the same finite native cap mean. -/
theorem native_crossover_nested_expectation_le (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)),
      WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W₀
        (chosenAmbientWPLift W₀ g (n g)) (sourceLabels g) hs) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ g in atTop,
      let m := ∫ X, (originalCrossoverCapCount H X:ℝ) ∂wpProbability G g (n g)
      let N (X : G.Moduli g (n g) (fun _=>0)) :=
        (Fintype.card (NativeCrossoverNestedCandidatesAtLift A hc T X
          (chosenAmbientWPLift W₀ g (n g) X) (sourceLabels g X)):ℝ≥0∞)
      (∫⁻ X, N X ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (a*m*(crossoverCapLength g)^2) := by
  obtain ⟨a,ha,hA⟩ := original_crossover_nested_path_mean_le_cap_mean T MI n hn c hcubic₀ hcubic
  refine ⟨a,ha,?_⟩
  filter_upwards [hA,eventually_ge_atTop (3:ℕ)] with g hA hg
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  have h11 : (g,n g) ≠ (1,1) := fun h => by have := congrArg Prod.fst h; omega
  have h20 : (g,n g) ≠ (2,0) := fun h => by have := congrArg Prod.fst h; omega
  dsimp only
  exact (native_crossover_nested_count_mean_eq A hc T (sourceLabels g) W₀ Slices MI
    hs (hLabels g hs) h11 h20).2.trans_le hA

end CubicLimit

end WP.V5.DenseCapCount
