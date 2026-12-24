import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedPairs
import Papers.WP.Proof.RandomGeometry.V5Dense.DensePhysicalWaist
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreCount
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRoot
import Papers.WP.Proof.Spectral.Supercritical.RootLeafIsolation.Combinatorial

/-! The fixed-score compact-mark cap argument in Corollary 18.4, throughout
the dense subcubic range of Lemma 18.2. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped Classical ENNReal Topology

namespace WP.V5.DenseGeometry
open WP WP.External
open WP.V5.DenseShifts WP.V5.DenseCapCount WP.V5.DenseScales
open WP.V5.Stage1.NestedPlanarOrbits WP.V5.EndpointWaists
open WP.RandomGeometry WP.RandomGeometry.PlanarCut WP.V5.DenseAllrCutCode WP.V5.Stage1.RootLeafIsolation WP.External.HyperbolicPacking
open scoped BigOperators
universe u v w z

/-- The true nested-pair parameter in Appendix P tends to zero throughout
the subcubic range, without the stronger logarithmic persistence hypothesis. -/
theorem subcubic_dense_eta_tendsto_zero (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop (𝓝 0)) :
    Tendsto (fun g => denseEta g (n g)) atTop (𝓝 0) := by
  have ht := hsub.div ((actual_epsilon_cusp_genus_ratio n hn).pow 3) (by norm_num : (5/2:ℝ)^3 ≠ 0)
  rw [zero_div] at ht
  have hs : Tendsto (fun g => denseEta g (n g)^2) atTop (𝓝 0) := by
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hg hng
    have hgR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
    have hnR : (0:ℝ)<n g := by exact_mod_cast (show 0<n g by omega)
    have he := (dense_parameters_positive P g (n g) hg hng).2.1
    have hPow : (Real.rpow (denseEpsilon g (n g)) (3/2:ℝ))^2 = denseEpsilon g (n g)^3 := by
      rw [Real.rpow_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul he.le]
      norm_num
    simp only [denseEta, Pi.div_apply, inv_pow, mul_pow, div_pow, hPow]
    field_simp [hgR.ne', hnR.ne', he.ne']
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  rw [Real.sqrt_zero] at hroot
  apply hroot.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hg hng
  have he := (dense_parameters_positive P g (n g) hg hng).2.1
  exact Real.sqrt_sq (inv_nonneg.mpr
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg he.le _)))

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- The original measurable nested-pair event is negligible at every
fixed score and fixed shortness threshold, over all subcubic dense sequences. -/
theorem subcubic_fixed_score_nested_pair_probability (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop (𝓝 0))
    (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    Tendsto (fun g => wpProbability G g (n g)
      (retainedPairEvent T (R/denseS P g (n g)) δ)) atTop (𝓝 0) := by
  obtain ⟨C, _, hmean⟩ := actual_retained_pair_mean_paper_scale T MI n hn
  have ht := (((subcubic_dense_eta_tendsto_zero P n hn hsub).const_mul C).mul_const (R^4))
  simp only [mul_zero, zero_mul] at ht
  have hbound := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hbound
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hmean] with g hm
  have hMarkov := meas_ge_le_lintegral_div (μ := wpProbability G g (n g))
    (all_retained_pair_statistic_measurable T MI (R/denseS P g (n g)) δ).aemeasurable
    (by norm_num : (1:ℝ≥0∞) ≠ 0) (by norm_num : (1:ℝ≥0∞) ≠ ⊤)
  exact (by simpa only [retainedPairEvent, div_one] using hMarkov :
    wpProbability G g (n g) (retainedPairEvent T (R/denseS P g (n g)) δ) ≤
      ∫⁻ X, allRetainedPairStatistic T (R/denseS P g (n g)) δ X ∂wpProbability G g (n g)).trans
      (hm R δ hR hδ hδ₁)


private def fixedScoreCapFinset {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (R : ℝ) (marks : Set ℝ) : Finset (H.Primitive g n X) :=
  (capScoreMarkIndices g n marks).biUnion fun j =>
    (H.shortPrimitive X (capScoreRadius P g n (j+2) R)).filter
      (fun e => ∃ S : Finset (Fin n), H.planarSide e = some S ∧ S.card = j+2)

private theorem fixed_score_cap_finset_card {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (R : ℝ) (marks : Set ℝ) : (fixedScoreCapFinset (H := H) X R marks).card = capScoreCount H X R marks := by
  unfold fixedScoreCapFinset capScoreCount
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    unfold HyperbolicCurveGeometry.planarCount
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro e
    simp only [Finset.mem_filter,H.mem_shortPrimitive]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨S,hS,hi⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨Q,hQ,hj⟩ := (Finset.mem_filter.mp he').2
    have h := Option.some.inj (hS.symm.trans hQ)
    subst Q
    exact hij (by omega)

private theorem fixed_score_cap_finset_mem {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (R : ℝ) (marks : Set ℝ) (γ : H.Primitive g n X) :
    γ ∈ fixedScoreCapFinset (H := H) X R marks ↔ ∃ S : Finset (Fin n),
      H.planarSide γ = some S ∧ capScore P g n S.card (H.length γ) ≤ R ∧ capMark g n S.card ∈ marks := by
  constructor
  · intro hγ
    obtain ⟨j,hj,hmem⟩ := Finset.mem_biUnion.mp hγ
    obtain ⟨hL,S,hS,hcard⟩ := Finset.mem_filter.mp hmem
    refine ⟨S,hS,?_,?_⟩
    · rw [hcard]
      exact (capScore_le_iff_length_le P hg hn (by omega) R _).mpr ((H.mem_shortPrimitive ..).mp hL)
    · rw [hcard]
      exact (Finset.mem_filter.mp hj).2
  · rintro ⟨S,hS,hR,hm⟩
    have hmin := H.planar_stable γ S hS
    have hmax : S.card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ S
    let j := S.card-2
    have hj : j+2=S.card := by dsimp [j]; omega
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hj ▸ ?_⟩,?_⟩
    · simpa only [hj] using hm
    · apply Finset.mem_filter.mpr
      refine ⟨(H.mem_shortPrimitive ..).mpr ?_,S,hS,hj.symm⟩
      rw [hj]
      exact (capScore_le_iff_length_le P hg hn hmin R _).mp hR

/-- Every fixed compact mark interval gives one simultaneous physical cut.
Off the genuine negligible nested-pair event, each counted cap is the
single leaf of that cut, with its own original cusp labels. -/
theorem subcubic_fixed_score_caps_actual_star
    (C : CollarGeometry G H T) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop (𝓝 0))
    (R a b δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (hshort : δ < 2 * Real.arsinh 1) :
    ∀ᶠ g in atTop, ∀ (X : G.Moduli g (n g) (fun _ => 0)),
      X ∉ retainedPairEvent T ((R/physicalP)/denseS P g (n g)) δ →
      let r := capScoreCount H X R (Ioc a b)
      ∃ (γ : Fin r → H.Primitive g (n g) X) (o : T.Orbit g (n g) r)
        (root : Fin (T.cut o).components) (U : Fin r → Finset (Fin (T.cut o).components)),
        T.orbitMem o X γ ∧ (T.cut o).genus root = g ∧
        (∀ i, H.length (γ i) ≤ δ ∧ (T.cut o).IsSide i (U i) ∧
          (T.cut o).SideGenus (U i) 0 ∧
          H.planarSide (γ i) = some ((T.cut o).cuspSet (U i)) ∧
          capScore P g (n g) ((T.cut o).cuspSet (U i)).card (H.length (γ i)) ≤ R ∧
          capMark g (n g) ((T.cut o).cuspSet (U i)).card ∈ Ioc a b ∧
          U i = {PlanarCut.childEnd (T.cut o) U i} ∧
          PlanarCut.parentEnd (T.cut o) U i = root) := by
  have hwaist := (subcubic_physical_waist_zero P n hn hsub R b).eventually_lt_const hδ
  filter_upwards [eventually_ge_atTop (17:ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2,
    hwaist] with g hg hng hL
  intro X hbad
  dsimp only
  let F := fixedScoreCapFinset (H := H) X R (Ioc a b)
  let e := (finCongr (fixed_score_cap_finset_card (H := H) X R (Ioc a b)).symm).trans
    ((Finset.equivFin F).symm)
  let γ := fun i => (e i).val
  have hγ (i) := (fixed_score_cap_finset_mem (by omega : 1 ≤ g) hng X R (Ioc a b) (γ i)).mp
    (e i).property
  have hLγ (i) : H.length (γ i) ≤ δ := by
    obtain ⟨S,hS,hscore,hmark⟩ := hγ i
    have hs := H.planar_stable (γ i) S hS
    have hscale := dense_parameters_positive P g (n g) (by omega) hng
    have hm : (S.card:ℝ)-1 ≤ b/denseEpsilon g (n g) := by
      apply (le_div_iff₀ hscale.2.1).mpr
      rw [mul_comm]
      exact hmark.2
    have hlen := (capScore_le_iff_length_le P (by omega : 1 ≤ g) hng hs R _).mp hscore
    apply hlen.trans
    apply le_of_lt (lt_of_le_of_lt ?_ hL)
    unfold capScoreRadius
    calc
      _ ≤ R*(b/denseEpsilon g (n g))/denseS P g (n g) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hR) hscale.2.2.2.2.le
      _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have hi : Function.Injective γ := fun _ _ h => e.injective (Subtype.ext h)
  have hs (i) := H.planar_simple (γ i) _ (hγ i).choose_spec.1
  obtain ⟨o,ho,_⟩ := T.orbit_partition X γ hi hs (fun i j hij =>
    C.shortSimple_disjoint _ _ (hi.ne hij) (hs i) (hs j)
      ((hLγ i).trans_lt hshort) ((hLγ j).trans_lt hshort))
  let S := fun i => (hγ i).choose
  have hS (i) := (hγ i).choose_spec
  have hSide (i) : (T.cut o).PlanarSide i (S i) :=
    (T.planarSide_iff o X γ ho (by omega) i _).mp (hS i).1
  let U := fun i => (hSide i).choose
  have hU (i) := (hSide i).choose_spec
  let O : GeneralPlanarOrbit T g (n g) _ (fun i => (S i).card) :=
    ⟨o,fun i => ⟨S i,hSide i,rfl⟩⟩
  let root := actualGenusRoot T (by omega : 1 ≤ g) O
  have hroot := (actualGenusRoot_spec T (by omega : 1 ≤ g) O).1
  have hnot (i) : root ∉ U i := by
    intro h
    have hz := planar_side_genus_zero _ (T.cut_connected o)
      (fun i => ⟨U i,(hU i).1⟩) i (U i) (hU i).1 (hU i).2.1 root h
    exact (Nat.ne_of_gt (by omega : 0 < g)) (hroot.symm.trans hz)
  have hN (i j) (hij : (S i) ⊂ (S j)) : False := by
    apply hbad
    have hp : physicalP ≠ 0 := by unfold physicalP; positivity
    have hscale := dense_parameters_positive P g (n g) (by omega) hng
    have hτ (i) : H.length (γ i) ≤
        physicalP*(R/physicalP/denseS P g (n g))*(((S i).card:ℝ)-1) := by
      have h := (capScore_le_iff_length_le P (by omega : 1 ≤ g) hng
        (H.planar_stable (γ i) (S i) (hS i).1) R _).mp (hS i).2.1
      apply h.trans_eq
      unfold capScoreRadius
      field_simp [hp,hscale.2.2.2.2.ne']
    exact actual_eligible_nested_pair_mem_retained_event T C hg X (γ j) (γ i) (S j) (S i)
      (hS j).1 (hS i).1 hij _ δ hshort (hLγ j) (hLγ i) (hτ j) (hτ i)
  refine ⟨γ,o,root,U,ho,hroot,?_⟩
  intro i
  obtain ⟨hLeaf,hParent,_⟩ := isolated_root_leaf_of_no_nested_cusp_side (T.cut o)
    (T.cut_connected o) U (fun i => (hU i).1) (fun i => (hU i).2.1)
    (T.cut_stable o) root hnot i (fun j _ h => by
      have hi := (hU i).2.2
      have hj := (hU j).2.2
      rw [hi,hj] at h
      exact h.elim (hN j i) (hN i j))
  have hlabel := (hU i).2.2
  refine ⟨hLγ i,(hU i).1,(hU i).2.1,?_,?_,?_,hLeaf,hParent⟩
  · rw [hlabel]
    exact (hS i).1
  · rw [hlabel]
    exact (hS i).2.1
  · rw [hlabel]
    exact (hS i).2.2

end WP.V5.DenseGeometry
