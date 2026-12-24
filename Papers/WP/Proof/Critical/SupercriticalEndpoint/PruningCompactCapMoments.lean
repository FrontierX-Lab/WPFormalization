import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCapMarkLawTransfer
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMixedFactorialCount

/-! Exact mixed factorial moments of genuine compact-mark cap-score counts.
The same physical cap catalog supplies the point-process and orbit counts. -/

noncomputable section
set_option autoImplicit false
universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set Filter MeasureTheory WP.External WP.Probability WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.DenseShifts
open WP.V5.DenseScales WP.V5.EndpointWaists
open scoped NNReal ENNReal _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G) {g n : ℕ}

lemma originalCapScorePoint_no_zero (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (marks : Set ℝ) :
    (originalCapScorePoint H X marks).toMeasure {0} = 0 := by
  have he : (nnrealPrefixWindow 0).carrier = ({0} : Set ℝ≥0) := by
    ext x
    change x ≤ 0 ↔ x ∈ ({0} : Set ℝ≥0)
    rw [mem_singleton_iff, nonpos_iff_eq_zero]
  rw [← he, PointMeasure.count_spec, originalCapScorePoint_prefix_count H hg hn]
  have hz : capScoreCount H X 0 marks = 0 := by
    apply Nat.eq_zero_of_not_pos
    rintro hpos
    obtain ⟨γ, S, hS, hscore, _⟩ := (capScoreCount_pos_iff H hg hn X 0 marks).mp hpos
    have hlen := (capScore_le_iff_length_le P hg hn (H.planar_stable γ S hS) 0 _).mp hscore
    simp only [capScoreRadius, zero_mul, zero_div] at hlen
    exact (H.length_pos γ).not_ge hlen
  simp only [NNReal.coe_zero, hz, Nat.cast_zero]

private def capPrefixCatalog (X : G.Moduli g n (fun _ => 0)) (L t : ℝ) (marks : Set ℝ) :
    Finset (H.Primitive g n X) := by
  classical
  exact (H.shortPrimitive X L).filter fun γ =>
    ∃ S : Finset (Fin n), H.planarSide γ = some S ∧
      capScore P g n S.card (H.length γ) ≤ t ∧ capMark g n S.card ∈ marks

private lemma mem_capPrefixCatalog (X : G.Moduli g n (fun _ => 0))
    (L t : ℝ) (marks : Set ℝ) (γ : H.Primitive g n X) :
    γ ∈ capPrefixCatalog H X L t marks ↔ H.length γ ≤ L ∧
      ∃ S : Finset (Fin n), H.planarSide γ = some S ∧
        capScore P g n S.card (H.length γ) ≤ t ∧ capMark g n S.card ∈ marks := by
  classical
  simp only [capPrefixCatalog, Finset.mem_filter, H.mem_shortPrimitive]

private lemma capPrefixCatalog_card (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (L t : ℝ) (marks : Set ℝ)
    (hL : ∀ j ∈ capScoreMarkIndices g n marks, capScoreRadius P g n (j + 2) t ≤ L) :
    (capPrefixCatalog H X L t marks).card = capScoreCount H X t marks := by
  classical
  let I := capScoreMarkIndices g n marks
  let F (j : ℕ) := H.shortPlanar X (j + 2) (capScoreRadius P g n (j + 2) t)
  have he : capPrefixCatalog H X L t marks = I.biUnion F := by
    ext γ
    rw [mem_capPrefixCatalog, Finset.mem_biUnion]
    constructor
    · rintro ⟨_, S, hS, hs, hm⟩
      have hmin := H.planar_stable γ S hS
      have hmax : S.card ≤ n := by simpa using Finset.card_le_univ S
      let j := S.card - 2
      have hk : S.card = j + 2 := by dsimp only [j]; omega
      have hj : j ∈ I := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_range.mpr (by omega), by rwa [← hk]⟩
      refine ⟨j, hj, (H.mem_shortPlanar X _ _ γ).mpr ⟨?_, S, hS, hk⟩⟩
      rw [← hk]
      exact (capScore_le_iff_length_le P hg hn hmin t _).mp hs
    · rintro ⟨j, hj, hγ⟩
      obtain ⟨hh, S, hS, hk⟩ := (H.mem_shortPlanar X _ _ γ).mp hγ
      refine ⟨hh.trans (hL j hj), S, hS, ?_, ?_⟩
      · rw [hk]
        exact (capScore_le_iff_length_le P hg hn (by omega) t _).mpr hh
      · rw [hk]
        exact (Finset.mem_filter.mp hj).2
  rw [he, Finset.card_biUnion, capScoreCount]
  · simp only [I, F, H.planarCount_eq_card]
  · intro j _ k _ hne
    exact shortPlanar_different_type_disjoint H X _ _ (by omega) _ _

private lemma capRectangleCatalog_card_of_bound (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (L a b : ℝ) (s t : ℝ≥0) (hst : s ≤ t)
    (hL : ∀ j ∈ capScoreMarkIndices g n (Ioc a b), capScoreRadius P g n (j + 2) t ≤ L) :
    (capRectangleCatalog H X L s t a b).card =
      (originalCapScorePoint H X (Ioc a b)).count ℝ≥0 (nnrealIocWindow s t) := by
  classical
  let U := capPrefixCatalog H X L t (Ioc a b)
  let V := capPrefixCatalog H X L s (Ioc a b)
  have hV : V ⊆ U := by
    intro γ hγ
    obtain ⟨hγL, S, hS, hγs, hγm⟩ := (mem_capPrefixCatalog H X L s _ γ).mp hγ
    exact (mem_capPrefixCatalog H X L t _ γ).mpr
      ⟨hγL, S, hS, hγs.trans (NNReal.coe_le_coe.mpr hst), hγm⟩
  have he : capRectangleCatalog H X L s t a b = U \ V := by
    ext γ
    rw [mem_capRectangleCatalog, Finset.mem_sdiff, mem_capPrefixCatalog, mem_capPrefixCatalog]
    constructor
    · rintro ⟨hγL, S, hS, ⟨hlo, hhi⟩, hm⟩
      refine ⟨⟨hγL, S, hS, hhi, hm⟩, ?_⟩
      rintro ⟨_, S', hS', hs', _⟩
      obtain rfl : S = S' := Option.some.inj (hS.symm.trans hS')
      exact hlo.not_ge hs'
    · rintro ⟨⟨hγL, S, hS, hhi, hm⟩, hnmem⟩
      exact ⟨hγL, S, hS, ⟨lt_of_not_ge (fun hlo => hnmem
        ⟨hγL, S, hS, hlo, hm⟩), hhi⟩, hm⟩
  have hLs (j : ℕ) (hj : j ∈ capScoreMarkIndices g n (Ioc a b)) :
      capScoreRadius P g n (j + 2) s ≤ L := by
    apply le_trans _ (hL j hj)
    have hS := (dense_parameters_positive P g n hg hn).2.2.2.2
    unfold capScoreRadius
    apply div_le_div_of_nonneg_right _ hS.le
    apply mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hst)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [he, Finset.card_sdiff_of_subset hV, PointMeasure.count_nnrealIoc,
    originalCapScorePoint_prefix_count H hg hn, originalCapScorePoint_prefix_count H hg hn]
  rw [capPrefixCatalog_card H hg hn X L t _ hL, capPrefixCatalog_card H hg hn X L s _ hLs]

private lemma capMixedFactorial_eq_tuple_card {d R : ℕ}
    (hg : 1 ≤ g) (hn : 2 ≤ n) (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (α : Fin d → ℕ) (hR : (∑ i, α i) = R) (s t a b : Fin d → ℝ)
    (hdis : Pairwise (fun i j => Disjoint
      (Ioc (s i) (t i) ×ˢ Ioc (a i) (b i)) (Ioc (s j) (t j) ×ˢ Ioc (a j) (b j)))) :
    let e := (mixedSlotsEquiv α).trans (finCongr hR)
    (∏ i, (capRectangleCatalog H X L (s i) (t i) (a i) (b i)).card.descFactorial (α i)) =
      Nat.card (CapRectangleTuple H X L (fun i => s (e.symm i).1) (fun i => t (e.symm i).1)
        (fun i => a (e.symm i).1) (fun i => b (e.symm i).1)) := by
  subst R
  simpa only [finCongr_refl, Equiv.trans_refl, capRectangleTuple_card H hg hn]
    using original_cap_mixed_factorial_eq_sum H hg hn X L α s t a b hdis

private lemma capRadius_le_common_support (hg : 1 ≤ g) (hn : 2 ≤ n)
    (u W M : ℝ) (hu : 0 ≤ u) (hW : u ≤ W) {j : ℕ}
    (hj : capMark g n (j + 2) ≤ M) :
    capScoreRadius P g n (j + 2) u ≤ W * M / (denseEpsilon g n * denseS P g n) := by
  have hpos := dense_parameters_positive P g n hg hn
  have hε := hpos.2.1
  have hS := hpos.2.2.2.2
  have hm : 0 ≤ capMark g n (j + 2) := by
    unfold capMark
    apply mul_nonneg hε.le
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have he : capScoreRadius P g n (j + 2) u = u * capMark g n (j + 2) /
      (denseEpsilon g n * denseS P g n) := by
    unfold capScoreRadius capMark
    field_simp [hε.ne', hS.ne']
  rw [he]
  exact div_le_div_of_nonneg_right (mul_le_mul hW hj hm (hu.trans hW)) (mul_pos hε hS).le

variable (T : MulticurveTopology.{u, v, w, z} G H)
  (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

private lemma mark_of_capIndex {marks : Set ℝ} {j : ℕ}
    (h : j ∈ capScoreMarkIndices g n marks) : capMark g n (j + 2) ∈ marks := by
  classical
  exact (Finset.mem_filter.mp h).2

include T C MI in
private theorem capRectangleTuple_card_integrable (hg : 1 ≤ g) (hn : 2 ≤ n)
    {R : ℕ} (L : ℝ) (hL : L < 2 * Real.arsinh 1) (s t a b : Fin R → ℝ)
    (hwin : ∀ (j : CapStarAllocation g n R a b) i,
      capStarScoreWindow P g n R (fun l => (j l).val) s t i ⊆ Icc 0 L) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      (Nat.card (CapRectangleTuple H X L s t a b) : ℝ)) (wpProbability G g n) := by
  classical
  let _ := wpProbability_isFinite G g n
  simp_rw [capRectangleTuple_card H hg hn, Nat.cast_sum]
  exact integrable_finsetSum _ (fun j _ => generalPlanarWindowCount_integrable H T C MI hg _ L hL _
    (fun _ => measurableSet_Ioc) (hwin j) _)

include T C MI in
/-- The actual mixed factorial expectations once the single nonstar block of
P.1 is controlled. Both the mark and the score rectangles may vary by slot. -/
theorem original_compact_cap_mixed_factorial_limits (ng : ℕ → ℕ) (hng : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g : ℝ) / (g : ℝ)^3) atTop (𝓝 0))
    (hrem : ∀ (r : ℕ) (s t a b : Fin (r + 1) → ℝ),
      (∀ i, 0 ≤ s i) → (∀ i, s i ≤ t i) → (∀ i, 0 < a i) → (∀ i, a i < b i) →
      Tendsto (fun g => remainderCapRectangleMoment H T g (ng g) (r + 1) s t a b) atTop (𝓝 0))
    {d : ℕ} (s t : Fin d → ℝ≥0) (a b : Fin d → ℝ) (hst : ∀ i, s i ≤ t i)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i)
    (hdis : Pairwise (fun i j => Disjoint
      (Ioc (s i : ℝ) (t i) ×ˢ Ioc (a i) (b i)) (Ioc (s j : ℝ) (t j) ×ˢ Ioc (a j) (b j)))) :
    ∀ α : Fin d → ℕ,
      Tendsto (fun g => ∫⁻ X : G.Moduli g (ng g) (fun _ => 0),
        ∏ i : Fin d, ((((originalCapScorePoint H X (Ioc (a i) (b i))).count ℝ≥0
          (nnrealIocWindow (s i) (t i))).descFactorial (α i) : ℕ) : ℝ≥0∞) ∂wpProbability G g (ng g))
        atTop (𝓝 (∏ i : Fin d, ENNReal.ofReal (((t i : ℝ)^2 - (s i : ℝ)^2) *
          (capMarkGammaLaw : Measure ℝ).real (Ioc (a i) (b i))) ^ (α i))) := by
  classical
  intro α
  let p (i : Fin d) := ((t i : ℝ)^2 - (s i : ℝ)^2) *
    (capMarkGammaLaw : Measure ℝ).real (Ioc (a i) (b i))
  have hp (i : Fin d) : 0 ≤ p i := mul_nonneg
    (sub_nonneg.mpr (pow_le_pow_left₀ (s i).property (NNReal.coe_le_coe.mpr (hst i)) 2))
    ENNReal.toReal_nonneg
  have hprob := WP.Spectral.wpProbability_eventually_probability P G ng
    ((dense_cusps_tendsto ng hng).eventually_ge_atTop 1)
  cases hR : (∑ i, α i) with
  | zero =>
    have hzero : ∀ i, α i = 0 := fun i => Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (f := α) (by intros; omega) (Finset.mem_univ i)).trans_eq hR)
    simp only [hzero, Nat.descFactorial_zero, Nat.cast_one, Finset.prod_const_one, pow_zero]
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ≥0∞)) atTop (𝓝 1)).congr'
    filter_upwards [hprob] with g hμ
    have := hμ
    simp
  | succ r =>
    let e := (mixedSlotsEquiv α).trans (finCongr hR)
    let j (i : Fin (r+1)) := (e.symm i).1
    let s' : Fin (r+1) → ℝ := fun i => s (j i)
    let t' : Fin (r+1) → ℝ := fun i => t (j i)
    let a' : Fin (r+1) → ℝ := fun i => a (j i)
    let b' : Fin (r+1) → ℝ := fun i => b (j i)
    let W : ℝ := ∑ i, (t i : ℝ)
    let M : ℝ := ∑ i, b i
    let L := fun g => W*M / (denseEpsilon g (ng g) * denseS P g (ng g))
    have htW (i : Fin d) : (t i : ℝ) ≤ W :=
      Finset.single_le_sum (fun k _ => (t k).property) (Finset.mem_univ i)
    have hbM (i : Fin d) : b i ≤ M :=
      Finset.single_le_sum (fun k _ => ((ha k).trans (hab k)).le) (Finset.mem_univ i)
    have hdecomp := subcubic_cap_rectangle_moment_decomposition H T C MI ng hng hsub
      W M s' t' a' b' (fun i => (s (j i)).property) (fun i => NNReal.coe_le_coe.mpr (hst (j i)))
      (fun i => htW (j i)) (fun i => hbM (j i))
    have hcut : ∀ᶠ g in atTop, L g < 2 * Real.arsinh 1 :=
      (subcubic_physical_waist_zero P ng hng hsub W M).eventually_lt_const
        (mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr zero_lt_one))
    have hstar := original_ordered_disjoint_cap_factorial_block_tendsto T MI ng hng hsub
      r s' t' a' b' (fun i => (s (j i)).property) (fun i => NNReal.coe_le_coe.mpr (hst (j i)))
      (fun i => (ha (j i)).le) (fun i => hab (j i))
    have hvanish := hrem r s' t' a' b' (fun i => (s (j i)).property)
      (fun i => NNReal.coe_le_coe.mpr (hst (j i))) (fun i => ha (j i)) (fun i => hab (j i))
    have hsum := hstar.add hvanish
    rw [add_zero] at hsum
    have hrate : ENNReal.ofReal (∏ i, p (j i)) = ∏ i, ENNReal.ofReal (p i) ^ α i := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => hp _)]
      exact mixedSlots_prod α (r + 1) e (fun i => ENNReal.ofReal (p i))
    change Tendsto _ atTop (𝓝 (∏ i, p (j i))) at hsum
    have hresult := ENNReal.tendsto_ofReal hsum
    rw [hrate] at hresult
    apply hresult.congr'
    filter_upwards [hdecomp, hcut, eventually_ge_atTop (1 : ℕ),
      (dense_cusps_tendsto ng hng).eventually_ge_atTop 2] with g hd hl hg hn
    rw [← hd.2]
    have hsupport (i : Fin d) (k : ℕ) (hk : k ∈ capScoreMarkIndices g (ng g) (Ioc (a i) (b i))) :
        capScoreRadius P g (ng g) (k + 2) (t i) ≤ L g :=
      capRadius_le_common_support hg hn (t i) W M (t i).property (htW i)
        ((mark_of_capIndex hk).2.trans (hbM i))
    have hwin (k : CapStarAllocation g (ng g) (r+1) a' b') (i : Fin (r+1)) :
        capStarScoreWindow P g (ng g) (r+1) (fun l => (k l).val) s' t' i ⊆ Icc 0 (L g) := by
      intro x hx
      refine ⟨?_, hx.2.trans (hsupport (j i) (k i).val (k i).property)⟩
      apply le_trans _ hx.1.le
      have hS := (dense_parameters_positive P g (ng g) hg hn).2.2.2.2
      unfold capScoreRadius
      apply div_nonneg (mul_nonneg (s (j i)).property _) hS.le
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (k i).val]
    rw [ofReal_integral_eq_lintegral_ofReal (capRectangleTuple_card_integrable H T C MI
      hg hn (L g) hl s' t' a' b' hwin) (Eventually.of_forall (fun _ => by positivity))]
    congr 1
    funext X
    have hcard := capMixedFactorial_eq_tuple_card H hg hn X (L g) α hR
      (fun i => (s i : ℝ)) (fun i => (t i : ℝ)) a b hdis
    dsimp only at hcard
    rw [← hcard, ENNReal.ofReal_natCast, Nat.cast_prod]
    exact Finset.prod_congr rfl (fun i _ => by rw [capRectangleCatalog_card_of_bound H hg hn X
      (L g) (a i) (b i) (s i) (t i) (hst i) (hsupport i)])

end WP.V5.Stage1.PruningCapScoreComparison
