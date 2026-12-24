import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreCount
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedPairCount
import Papers.WP.Proof.RandomGeometry.V5Dense.DensePhysicalWaist

/-! The actual two-edge nested bound in Appendix P.1, at compact
mark and bounded score under the full subcubic hypothesis. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointWaists

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.DenseCapCount WP.V5.DenseShifts WP.V5.DenseScales
open WP.V5.Stage1.NestedPlanarOrbits
open scoped ENNReal _root_.Topology

/-- The exact overlap scale vanishes in the dense subcubic regime of
Lemma 18.2. -/
theorem subcubic_denseEta_tendsto_zero (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0)) :
    Tendsto (fun g => denseEta g (n g)) atTop (𝓝 0) := by
  obtain ⟨_, C, _, _, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  have ht := ((subcubic_epsilonS_tendsto P n hn hsub).inv_tendsto_atTop.pow 2).const_mul C
  have ht' : Tendsto (fun g => C / (denseEpsilon g (n g) * denseS P g (n g)) ^ 2)
      atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, Pi.inv_apply,
      inv_pow, div_eq_mul_inv] using ht
  apply squeeze_zero' ?_ ?_ ht'
  · filter_upwards [hscale] with g h
    exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg h.1.le _))
  · filter_upwards [hscale, (dense_cusps_tendsto n hn).eventually_ge_atTop 1] with
      g ⟨he, _, hS, _, hscale⟩ hn₁
    let N : ℝ := n g
    let e := denseEpsilon g (n g)
    let S := denseS P g (n g)
    let s := Real.sqrt e
    have hN : 0 < N := by
      change 0 < (n g : ℝ)
      exact_mod_cast (show 0 < n g by omega)
    have hs : 0 < s := Real.sqrt_pos.mpr he
    have heq : e = s ^ 2 := (Real.sq_sqrt he.le).symm
    have h3 : e ^ (3 / 2 : ℝ) = e * s := by
      calc
        _ = e ^ (1 + 1 / 2 : ℝ) := by congr 1; norm_num
        _ = e ^ (1 : ℝ) * e ^ (1 / 2 : ℝ) := Real.rpow_add he _ _
        _ = _ := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
    calc
      denseEta g (n g) = (s * S ^ 2 / N) / (e * S) ^ 2 := by
        change (N * e ^ (3 / 2 : ℝ))⁻¹ = _
        rw [h3, heq]
        field_simp [hN.ne', hs.ne', hS.ne']
        exact (div_self hS.ne').symm
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hN).mpr hscale) (sq_nonneg _)

/-- Normalization of the all-r nonstar prefactor in Appendix P.1.
This is the final scale step after obtaining the rooted-tree cusp-sum bound. -/
theorem dense_nonstar_prefactor_le_eta_power (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (r d : ℕ) (hd : d ≤ r) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ g in atTop,
      (n g : ℝ) ^ d / (denseS P g (n g)) ^ (2 * r) *
        (denseEpsilon g (n g)) ^ (-(2 * (r : ℝ) - 3 / 2 * (d : ℝ))) ≤
      B * (denseEta g (n g)) ^ (r - d) := by
  obtain ⟨c, _, hc, _, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  refine ⟨(c⁻¹) ^ r, pow_pos (inv_pos.mpr hc) _, ?_⟩
  filter_upwards [hscale, (dense_cusps_tendsto n hn).eventually_ge_atTop 1] with
    g ⟨he, _, hS, hlower, _⟩ hn₁
  let N : ℝ := n g
  let e := denseEpsilon g (n g)
  let S := denseS P g (n g)
  let s := Real.sqrt e
  have hN : 0 < N := by
    change 0 < (n g : ℝ)
    exact_mod_cast (show 0 < n g by omega)
  have hs : 0 < s := Real.sqrt_pos.mpr he
  have hspace : 3 * d ≤ 4 * r := by omega
  let k := r - d
  have hk : r = d + k := by omega
  have hp : 4 * r - 3 * d = r + 3 * k := by omega
  have hE : (-(2 * (r : ℝ) - 3 / 2 * (d : ℝ))) =
      -((1 / 2 : ℝ) * ((4 * r - 3 * d : ℕ) : ℝ)) := by
    push_cast [Nat.cast_sub hspace]
    ring
  have hPower (j : ℕ) : e ^ ((1 / 2 : ℝ) * (j : ℝ)) = s ^ j := by
    rw [Real.rpow_mul_natCast he.le, ← Real.sqrt_eq_rpow]
  have he3 : e ^ (3 / 2 : ℝ) = s ^ 3 := by
    convert hPower 3 using 1
    norm_num
  have hratio : N / (s * S ^ 2) ≤ c⁻¹ := by
    apply (div_le_iff₀ (mul_pos hs (pow_pos hS _))).mpr
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm N c] using hlower)
  change N ^ d / S ^ (2 * r) * e ^ _ ≤ _ * ((N * e ^ (3 / 2 : ℝ))⁻¹) ^ k
  rw [hE, Real.rpow_neg he.le, hPower, he3, hp]
  calc
    _ = (N / (s * S ^ 2)) ^ r * ((N * s ^ 3)⁻¹) ^ k := by
      rw [pow_add s r (3 * k), pow_mul S 2 r, pow_mul s 3 k, div_pow, mul_pow (s : ℝ),
        inv_pow, mul_pow N]
      have hpowN : N ^ r = N ^ d * N ^ k := by rw [← pow_add, ← hk]
      rw [hpowN]
      field_simp [hN.ne', hS.ne', hs.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)

/-- The exact all-r prefactor vanishes for every strict nonstar root
degree in the dense subcubic regime. -/
theorem subcubic_nonstar_prefactor_tendsto_zero (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (r d : ℕ) (hd : d < r) :
    Tendsto (fun g => (n g : ℝ) ^ d / (denseS P g (n g)) ^ (2 * r) *
        (denseEpsilon g (n g)) ^ (-(2 * (r : ℝ) - 3 / 2 * (d : ℝ)))) atTop (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := dense_nonstar_prefactor_le_eta_power P n hn r d hd.le
  obtain ⟨_, _, _, _, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  have ht := ((subcubic_denseEta_tendsto_zero P n hn hsub).pow (r - d)).const_mul B
  rw [zero_pow (by omega : r - d ≠ 0), mul_zero] at ht
  apply squeeze_zero' ?_ hB ht
  filter_upwards [hscale] with g h
  have he := h.1.le
  have hS := h.2.2.1.le
  positivity

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H)
  (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

include T C MI
set_option maxHeartbeats 1000000 in
-- The exact score scale, collar geometry and WP path integral use the same waists.
/-- The original WP nested-pair majorant at a compact mark and bounded
score window has probability `O_W(η)`. Off that measurable event no
actual cap pair in the whole window is strictly nested. -/
theorem subcubic_bounded_score_nested_pair_exclusion (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (W M : ℝ) (hW : 0 ≤ W) (_hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧
      ∃ E : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
        (∀ g, MeasurableSet (E g)) ∧
        Tendsto (fun g => wpProbability G g (n g) (E g)) atTop (𝓝 0) ∧
        ∀ᶠ g in atTop, wpProbability G g (n g) (E g) ≤
            ENNReal.ofReal (A * denseEta g (n g) * (W / physicalP) ^ 4) ∧
          ∀ X ∉ E g, ∀ outer inner : H.Primitive g (n g) X,
            ∀ U V : Finset (Fin (n g)), H.planarSide outer = some U →
              H.planarSide inner = some V →
              capMark g (n g) U.card ≤ M → capMark g (n g) V.card ≤ M →
              capScore P g (n g) U.card (H.length outer) ≤ W →
              capScore P g (n g) V.card (H.length inner) ≤ W → ¬ V ⊂ U := by
  let R := W / physicalP
  let δ := min 1 (Real.arsinh 1)
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hR : 0 ≤ R := div_nonneg hW hP.le
  have hδpos : 0 < δ := lt_min zero_lt_one (Real.arsinh_pos_iff.mpr zero_lt_one)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδC : δ < 2 * Real.arsinh 1 :=
    (min_le_right _ _).trans_lt (by linarith [Real.arsinh_pos_iff.mpr zero_lt_one])
  let τ g := R / denseS P g (n g)
  let E : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)) :=
    fun g => retainedPairEvent T (τ g) δ
  obtain ⟨A, hA, hmean⟩ := actual_retained_pair_mean_paper_scale T MI n hn
  have hprob : ∀ᶠ g in atTop, wpProbability G g (n g) (E g) ≤
      ENNReal.ofReal (A * denseEta g (n g) * R ^ 4) := by
    filter_upwards [hmean] with g hmean
    have hm := meas_ge_le_lintegral_div (μ := wpProbability G g (n g))
      (all_retained_pair_statistic_measurable T MI (τ g) δ).aemeasurable
      (by norm_num : (1 : ℝ≥0∞) ≠ 0) (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
    exact (by simpa only [E, retainedPairEvent, div_one] using hm :
      wpProbability G g (n g) (E g) ≤ ∫⁻ X, allRetainedPairStatistic T (τ g) δ X
        ∂wpProbability G g (n g)).trans (hmean R δ hR hδpos.le hδ₁)
  have ht := ((subcubic_denseEta_tendsto_zero P n hn hsub).const_mul A).mul_const (R ^ 4)
  have hb : Tendsto (fun g => ENNReal.ofReal (A * denseEta g (n g) * R ^ 4))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, zero_mul, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  refine ⟨A, hA, E, fun g => retained_pair_event_measurable T MI (τ g) δ, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall (fun _ => zero_le)) hprob
  have hwindow := (subcubic_physical_waist_zero P n hn hsub W M).eventually_lt_const hδpos
  filter_upwards [hprob, hwindow, eventually_ge_atTop (17 : ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hprob hw hg hng
  refine ⟨hprob, ?_⟩
  intro X hX outer inner U V hu hv hmU hmV hscoreU hscoreV hproper
  have hp := dense_parameters_positive P g (n g) (by omega) hng
  have he := hp.2.1
  have hS := hp.2.2.2.2
  have hbound (γ : H.Primitive g (n g) X) (S : Finset (Fin (n g)))
      (hs : H.planarSide γ = some S) (hm : capMark g (n g) S.card ≤ M)
      (hscore : capScore P g (n g) S.card (H.length γ) ≤ W) :
      H.length γ ≤ δ ∧ H.length γ ≤ physicalP * τ g * ((S.card : ℝ) - 1) := by
    have hL := (capScore_le_iff_length_le P (by omega) hng (H.planar_stable γ S hs) W _).mp hscore
    have hR : capScoreRadius P g (n g) S.card W =
        W * capMark g (n g) S.card / (denseEpsilon g (n g) * denseS P g (n g)) := by
      unfold capScoreRadius capMark
      field_simp [he.ne', hS.ne']
    have hτ : capScoreRadius P g (n g) S.card W =
        physicalP * τ g * ((S.card : ℝ) - 1) := by
      dsimp [capScoreRadius, τ, R]
      field_simp [hP.ne', hS.ne']
    refine ⟨hL.trans ?_, hL.trans_eq hτ⟩
    rw [hR]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hW)
      (mul_pos he hS).le).trans hw.le
  obtain ⟨hL₀, hτ₀⟩ := hbound outer U hu hmU hscoreU
  obtain ⟨hL₁, hτ₁⟩ := hbound inner V hv hmV hscoreV
  exact hX (actual_eligible_nested_pair_mem_retained_event T C hg X outer inner U V
    hu hv hproper (τ g) δ hδC hL₀ hL₁ hτ₀ hτ₁)

section NestedCount

variable (H) {g n : ℕ}

/-- Original pairs of distinct short planar caps, indexed once by the order
outer, inner. The cutoff is redundant eventually in each bounded window. -/
def capScoreNestedPairs (X : G.Moduli g n (fun _ => 0))
    (δ : ℝ) (scores marks : Set ℝ) : Finset (H.Primitive g n X × H.Primitive g n X) := by
  classical
  exact ((H.shortPrimitive X δ) ×ˢ (H.shortPrimitive X δ)).filter fun q =>
    ∃ U V : Finset (Fin n), H.planarSide q.1 = some U ∧ H.planarSide q.2 = some V ∧ V ⊂ U ∧
      capScore P g n U.card (H.length q.1) ∈ scores ∧
      capScore P g n V.card (H.length q.2) ∈ scores ∧
      capMark g n U.card ∈ marks ∧ capMark g n V.card ∈ marks

omit T C MI in
private lemma mem_capScoreNestedPairs (X : G.Moduli g n (fun _ => 0))
    (δ : ℝ) (scores marks : Set ℝ) (q : H.Primitive g n X × H.Primitive g n X) :
    q ∈ capScoreNestedPairs H X δ scores marks ↔
      (H.length q.1 ≤ δ ∧ H.length q.2 ≤ δ) ∧
        ∃ U V : Finset (Fin n), H.planarSide q.1 = some U ∧ H.planarSide q.2 = some V ∧
          V ⊂ U ∧ capScore P g n U.card (H.length q.1) ∈ scores ∧
          capScore P g n V.card (H.length q.2) ∈ scores ∧
          capMark g n U.card ∈ marks ∧ capMark g n V.card ∈ marks := by
  classical
  simp only [capScoreNestedPairs, Finset.mem_filter, Finset.mem_product, H.mem_shortPrimitive]

set_option maxHeartbeats 500000 in
/-- The exact primitive nested-pair count is measurable by the original
ordered multicurve orbit partition and a measurable length test on each orbit. -/
theorem capScoreNestedPairs_measurable (hg : 1 ≤ g) {δ : ℝ}
    (hδ : δ < 2 * Real.arsinh 1) (scores marks : Set ℝ) (hs : MeasurableSet scores) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      ((capScoreNestedPairs H X δ scores marks).card : ℝ≥0∞)) := by
  classical
  let J (o : T.Orbit g n 2) : Set (Fin 2 → ℝ) := {x |
    (x 0 ≤ δ ∧ x 1 ≤ δ) ∧
      ∃ U V : Finset (Fin n), (T.cut o).PlanarSide 0 U ∧ (T.cut o).PlanarSide 1 V ∧ V ⊂ U ∧
        capScore P g n U.card (x 0) ∈ scores ∧ capScore P g n V.card (x 1) ∈ scores ∧
        capMark g n U.card ∈ marks ∧ capMark g n V.card ∈ marks}
  let F (o : T.Orbit g n 2) : (Fin 2 → ℝ) → ℝ≥0∞ := (J o).indicator 1
  have hJ (o : T.Orbit g n 2) : MeasurableSet (J o) := by
    let E (i : Fin 2) (k : ℕ) := (fun x : Fin 2 → ℝ => capScore P g n k (x i)) ⁻¹' scores
    have hE (i : Fin 2) (k : ℕ) : MeasurableSet (E i k) := by
      apply hs.preimage
      unfold capScore
      exact ((measurable_pi_apply i).const_mul _).div_const _
    have heq : J o = ({x : Fin 2 → ℝ | x 0 ≤ δ} ∩ {x : Fin 2 → ℝ | x 1 ≤ δ}) ∩
        ⋃ U : Finset (Fin n), ⋃ V : Finset (Fin n),
          if (T.cut o).PlanarSide 0 U ∧ (T.cut o).PlanarSide 1 V ∧ V ⊂ U ∧
              capMark g n U.card ∈ marks ∧ capMark g n V.card ∈ marks then
            E 0 U.card ∩ E 1 V.card else ∅ := by
      ext x
      simp only [J, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
      constructor
      · rintro ⟨hδ, U, V, hU, hV, hsub, hsU, hsV, hmU, hmV⟩
        exact ⟨hδ, U, V, by simp [hU, hV, hsub, hmU, hmV, E, hsU, hsV]⟩
      · rintro ⟨hδ, U, V, h⟩
        split_ifs at h with hm
        · exact ⟨hδ, U, V, hm.1, hm.2.1, hm.2.2.1, h.1, h.2, hm.2.2.2.1, hm.2.2.2.2⟩
        · exact h.elim
    rw [heq]
    refine ((measurableSet_le (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_le (measurable_pi_apply 1) measurable_const)).inter ?_
    apply MeasurableSet.iUnion
    intro U
    apply MeasurableSet.iUnion
    intro V
    split_ifs
    · exact (hE 0 U.card).inter (hE 1 V.card)
    · exact MeasurableSet.empty
  have hf (o : T.Orbit g n 2) : Measurable (F o) := measurable_const.indicator (hJ o)
  have heq (X : G.Moduli g n (fun _ => 0)) :
      ((capScoreNestedPairs H X δ scores marks).card : ℝ≥0∞) = ∑ o, T.orbitSum o (F o) X := by
    let U (o : T.Orbit g n 2) := {γ : Fin 2 → H.Primitive g n X //
      T.orbitMem o X γ ∧ (fun i => H.length (γ i)) ∈ J o}
    let V := ↥(capScoreNestedPairs H X δ scores marks)
    have mem_iff (o : T.Orbit g n 2) (γ : Fin 2 → H.Primitive g n X) (ho : T.orbitMem o X γ) :
        (γ 0, γ 1) ∈ capScoreNestedPairs H X δ scores marks ↔
          (fun i => H.length (γ i)) ∈ J o := by
      rw [mem_capScoreNestedPairs]
      simp only [J, Set.mem_ofPred_eq, T.planarSide_iff o X γ ho hg]
    let forget : (Σ o, U o) → V := fun p =>
      ⟨(p.2.val 0, p.2.val 1), (mem_iff p.1 p.2.val p.2.property.1).2 p.2.property.2⟩
    have pair_orbit (q : V) :
        ∃! o : T.Orbit g n 2, T.orbitMem o X (![q.val.1, q.val.2]) := by
      obtain ⟨⟨hδ₀, hδ₁⟩, A, B, hA, hB, hsub, _⟩ :=
        (mem_capScoreNestedPairs H X δ scores marks q.val).1 q.property
      have hne : q.val.1 ≠ q.val.2 := by
        intro h
        rw [h, hB] at hA
        exact (ne_of_lt hsub) (Option.some.inj hA)
      let γ : Fin 2 → H.Primitive g n X := ![q.val.1, q.val.2]
      have hi : Function.Injective γ := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp_all [γ]
      have hsimp (i : Fin 2) : H.simple (γ i) := by
        fin_cases i
        · exact H.planar_simple q.val.1 A hA
        · exact H.planar_simple q.val.2 B hB
      have hshort (i : Fin 2) : H.length (γ i) < 2 * Real.arsinh 1 := by
        fin_cases i
        · exact hδ₀.trans_lt hδ
        · exact hδ₁.trans_lt hδ
      exact T.orbit_partition X γ hi hsimp (fun i j hij =>
        C.shortSimple_disjoint _ _ (hi.ne hij) (hsimp i) (hsimp j) (hshort i) (hshort j))
    have hforget : Function.Bijective forget := by
      constructor
      · rintro ⟨p, u⟩ ⟨q, v⟩ h
        have hv : u.val = v.val := by
          funext i
          have hp := congrArg Subtype.val h
          fin_cases i
          · exact congrArg Prod.fst hp
          · exact congrArg Prod.snd hp
        have hvec : (![u.val 0, u.val 1] : Fin 2 → H.Primitive g n X) = u.val := by
          funext i
          fin_cases i <;> rfl
        obtain ⟨o, _, hu⟩ := pair_orbit (forget ⟨p, u⟩)
        change ∀ y, T.orbitMem y X (![u.val 0, u.val 1]) → y = o at hu
        rw [hvec] at hu
        have he := (hu p u.property.1).trans (hu q (hv ▸ v.property.1)).symm
        subst q
        exact congrArg (Sigma.mk p) (Subtype.ext hv)
      · intro q
        obtain ⟨o, ho, _⟩ := pair_orbit q
        let γ : Fin 2 → H.Primitive g n X := ![q.val.1, q.val.2]
        have hp : (γ 0, γ 1) ∈ capScoreNestedPairs H X δ scores marks := q.property
        exact ⟨⟨o, ⟨γ, ho, (mem_iff o γ ho).1 hp⟩⟩, Subtype.ext rfl⟩
    let e := Equiv.ofBijective forget hforget
    calc
      _ = ∑' _ : V, (1 : ℝ≥0∞) := by
        simp [V, tsum_fintype]
      _ = ∑' _ : (Σ o, U o), (1 : ℝ≥0∞) := (e.tsum_eq (fun _ => (1 : ℝ≥0∞))).symm
      _ = _ := by
        rw [ENNReal.tsum_sigma', tsum_fintype]
        apply Finset.sum_congr rfl
        intro o _
        unfold MulticurveTopology.orbitSum F
        let J' : Set {γ : Fin 2 → H.Primitive g n X // T.orbitMem o X γ} :=
          {γ | (fun i => H.length (γ.val i)) ∈ J o}
        let e' : U o ≃ ↥J' :=
          (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
        change _ = ∑' q, J'.indicator (fun _ => (1 : ℝ≥0∞)) q
        rw [e'.tsum_eq (fun _ => (1 : ℝ≥0∞)), ← tsum_subtype J']
  simp_rw [heq]
  exact Finset.measurable_sum _ (fun o _ => MI.orbitSum_measurable o _ (hf o))

set_option maxHeartbeats 500000 in
-- Both the explicit geometric catalog and its measured path majorant are used.
/-- Lemma 18.2's nested pair expectation on the original WP space.
The physical length cutoff omits no pair in the given score and mark window. -/
theorem subcubic_capScoreNestedPairs_mean_le (ng : ℕ → ℕ)
    (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (scores marks : Set ℝ) (hs : MeasurableSet scores) (W M : ℝ) (hW : 0 ≤ W)
    (hsup : scores ⊆ Iic W) (hmsup : marks ⊆ Iic M) :
    let δ := min 1 (Real.arsinh 1)
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ g in atTop,
      Measurable (fun X : G.Moduli g (ng g) (fun _ => 0) =>
        ((capScoreNestedPairs H X δ scores marks).card : ℝ≥0∞)) ∧
      (∫⁻ X : G.Moduli g (ng g) (fun _ => 0),
        ((capScoreNestedPairs H X δ scores marks).card : ℝ≥0∞) ∂wpProbability G g (ng g)) ≤
        ENNReal.ofReal (A * denseEta g (ng g)) ∧
      ∀ (X : G.Moduli g (ng g) (fun _ => 0)) (q : H.Primitive g (ng g) X × H.Primitive g (ng g) X),
        q ∈ capScoreNestedPairs H X δ scores marks ↔
          ∃ U V : Finset (Fin (ng g)), H.planarSide q.1 = some U ∧ H.planarSide q.2 = some V ∧
            V ⊂ U ∧ capScore P g (ng g) U.card (H.length q.1) ∈ scores ∧
            capScore P g (ng g) V.card (H.length q.2) ∈ scores ∧
            capMark g (ng g) U.card ∈ marks ∧ capMark g (ng g) V.card ∈ marks := by
  intro δ
  let R := W / physicalP
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hR : 0 ≤ R := div_nonneg hW hP.le
  have hδpos : 0 < δ := lt_min zero_lt_one (Real.arsinh_pos_iff.mpr zero_lt_one)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδC : δ < 2 * Real.arsinh 1 :=
    (min_le_right _ _).trans_lt (by linarith [Real.arsinh_pos_iff.mpr zero_lt_one])
  obtain ⟨A, hA, hmean⟩ := actual_retained_pair_mean_paper_scale T MI ng hn
  refine ⟨A * (R ^ 4 + 1), by positivity, ?_⟩
  have hwindow := (subcubic_physical_waist_zero P ng hn hsub W M).eventually_lt_const hδpos
  filter_upwards [hmean, hwindow, eventually_ge_atTop (17 : ℕ),
    (dense_cusps_tendsto ng hn).eventually_ge_atTop 2] with g hmean hw hg hng
  have h1 : 1 ≤ g := by omega
  have hp := dense_parameters_positive P g (ng g) h1 hng
  have he := hp.2.1
  have hS := hp.2.2.2.2
  let τ := R / denseS P g (ng g)
  have hbound (X : G.Moduli g (ng g) (fun _ => 0)) (γ : H.Primitive g (ng g) X)
      (S : Finset (Fin (ng g))) (hside : H.planarSide γ = some S)
      (hm : capMark g (ng g) S.card ∈ marks)
      (hscore : capScore P g (ng g) S.card (H.length γ) ∈ scores) :
      H.length γ ≤ δ ∧ H.length γ ≤ physicalP * τ * ((S.card : ℝ) - 1) := by
    have hL := (capScore_le_iff_length_le P h1 hng (H.planar_stable γ S hside) W _).mp (hsup hscore)
    have hmark : capScoreRadius P g (ng g) S.card W =
        W * capMark g (ng g) S.card / (denseEpsilon g (ng g) * denseS P g (ng g)) := by
      unfold capScoreRadius capMark
      field_simp [he.ne', hS.ne']
    have hτ : capScoreRadius P g (ng g) S.card W = physicalP * τ * ((S.card : ℝ) - 1) := by
      dsimp [capScoreRadius, τ, R]
      field_simp [hP.ne', hS.ne']
    refine ⟨hL.trans ?_, hL.trans_eq hτ⟩
    rw [hmark]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmsup hm) hW)
      (mul_pos he hS).le).trans hw.le
  refine ⟨capScoreNestedPairs_measurable H T C MI h1 hδC scores marks hs, ?_, ?_⟩
  · have hDom (X : G.Moduli g (ng g) (fun _ => 0)) :
        ((capScoreNestedPairs H X δ scores marks).card : ℝ≥0∞) ≤
          allRetainedPairStatistic T τ δ X := by
      apply eligible_nested_pairs_card_le_statistic T C hg X τ δ hδC
      intro q hq
      obtain ⟨_, U, V, hu, hv, hsub, hsu, hsv, hmu, hmv⟩ :=
        (mem_capScoreNestedPairs H X δ scores marks q).mp hq
      exact ⟨U, V, hu, hv, hsub, (hbound X q.1 U hu hmu hsu).1, (hbound X q.2 V hv hmv hsv).1,
        (hbound X q.1 U hu hmu hsu).2, (hbound X q.2 V hv hmv hsv).2⟩
    refine ((lintegral_mono hDom).trans (hmean R δ hR hδpos.le hδ₁)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hη : 0 ≤ denseEta g (ng g) :=
      inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg he.le _))
    nlinarith [mul_nonneg hA.le hη]
  · intro X q
    rw [mem_capScoreNestedPairs]
    refine ⟨And.right, ?_⟩
    rintro ⟨U, V, hU, hV, hsub, hsU, hsV, hmU, hmV⟩
    exact ⟨⟨(hbound X q.1 U hU hmU hsU).1, (hbound X q.2 V hV hmV hsV).1⟩,
      U, V, hU, hV, hsub, hsU, hsV, hmU, hmV⟩

end NestedCount

end WP.V5.EndpointWaists
