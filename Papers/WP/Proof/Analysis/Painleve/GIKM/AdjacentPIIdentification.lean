import Papers.WP.Proof.Analysis.Painleve.GIKM.AdjacentNativeZero

/-! Global normal-form identification fixes the ordered actual PI/native
sides, including their prescribed pole values. Numerical Stokes and Hankel
jump estimates are not asserted. -/
noncomputable section
namespace WP.Analysis.PainleveAdjacentActual
open Complex Set Filter PainleveNativeActual PainleveGIKMActual
open PainleveBorel PainleveCommonRealization
open WP.External.PainleveAnalytic hiding action
open scoped Topology

lemma positive_real_mem_upper_nativeDomain {R t : ℝ} (ht : R < t) :
    (t : ℂ) ∈ nativeDomain .upper (Real.pi / 8) R := by
  refine ⟨t, 0, ht, ?_, ?_, ?_⟩
  · simp only [sideSign, one_mul]
    linarith [Real.pi_pos]
  · simp only [sideSign, one_mul]
    linarith [Real.pi_pos]
  · simp [ray]

/-- Every actual rotation member retains canonical meromorphic values;
rotation and constant multiplication do not choose new pole values. -/
theorem family_meromorphic (k : ℤ) : MeromorphicNFOn (family k) univ := by
  intro z _hz
  have hc : AnalyticAt ℂ (fun w : ℂ => rotationFactor k * w) z := by fun_prop
  have hm := (baseSolution_meromorphic (mem_univ (rotationFactor k * z))).comp_analyticAt hc
  have hs := hm.smul_const (s := rotationFactor k ^ 2)
  unfold family
  simpa only [Function.comp_def, Pi.smul_def, smul_eq_mul] using hs

/-- Real-tail equality plus genuine analyticity yields a full complex germ.
The nonzero derivative of the original coordinate transports it to PI space. -/
theorem family_one_eq_actualNativePI_upper_germ :
    ∃ z : ℂ, family 1 =ᶠ[𝓝 z] actualNativePI .upper := by
  obtain ⟨R, _hR, htail⟩ := family_one_native_real_tail
  obtain ⟨S, hS, ha⟩ := family_one_nativeSmall.analytic (Real.pi / 8)
    (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨T, _hT, hg⟩ := (actualNativeSolution_nativeSmall .upper).analytic (Real.pi / 8)
    (by positivity) (by linarith [Real.pi_pos])
  let a : ℝ := max R (max S T) + 1
  have haR : R < a := by dsimp [a]; linarith [le_max_left R (max S T)]
  have haS : S < a := by
    have := (le_max_left S T).trans (le_max_right R (max S T))
    dsimp [a]
    linarith
  have haT : T < a := by
    have := (le_max_right S T).trans (le_max_right R (max S T))
    dsimp [a]
    linarith
  have hmS := positive_real_mem_upper_nativeDomain haS
  have hmT := positive_real_mem_upper_nativeDomain haT
  have hreal : ∀ᶠ t : ℝ in 𝓝 a,
      nativeTransform (family 1) (t : ℂ) = actualNativeSolution .upper (t : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show a ∈ Ioi R from haR)] with t ht
    exact htail t ht.le
  have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] a) (𝓝[≠] (a : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [mem_compl_iff, mem_singleton_iff] at ht ⊢
    exact_mod_cast ht
  have heNative : nativeTransform (family 1) =ᶠ[𝓝 (a : ℂ)] actualNativeSolution .upper :=
    ((ha _ hmS).frequently_eq_iff_eventually_eq (hg _ hmT)).mp
      (hcast.frequently (hreal.filter_mono nhdsWithin_le_nhds).frequently)
  have hslit := nativeDomain_coordinate_slit .upper
    (show 0 < Real.pi / 8 by positivity) hS hmS
  have ha0 := slit_input_ne_zero hslit
  have heComp : (fun x => family 1 (coordinate x)) =ᶠ[𝓝 (a : ℂ)]
      (fun x => actualNativePI .upper (coordinate x)) := by
    filter_upwards [heNative] with x hx
    rw [← nativeTransform_reconstruct (family 1) x,
      ← nativeTransform_reconstruct (actualNativePI .upper) x]
    change (nativeTransform (family 1) x + 1 - 4 / (25 * x ^ 2)) * fifthRoot x ^ 2 =
      (actualNativeSolution .upper x + 1 - 4 / (25 * x ^ 2)) * fifthRoot x ^ 2
    rw [hx]
  refine ⟨coordinate (a : ℂ), ?_⟩
  rw [← (coordinate_analyticAt (a : ℂ) hslit).hasStrictDerivAt.map_nhds_eq
    (coordinate_deriv_ne_zero (a : ℂ) ha0 hslit)]
  exact heComp

/-- The adjacent index selected by the original sectors is literally one.
Equality is global, including all normal-form pole values. -/
theorem family_one_eq_actualNativePI_upper : family 1 = actualNativePI .upper := by
  obtain ⟨z, hz⟩ := family_one_eq_actualNativePI_upper_germ
  have he := MeromorphicContinuation.eqOn_of_germ (family_meromorphic 1)
    (actualNativePI_meromorphic .upper) isPreconnected_univ (mem_univ z) hz
  funext w
  exact he (mem_univ w)

/-- Ordered native objects: original index1 is upper, original index0 lower. -/
theorem native_family_sides :
    nativeTransform (family 1) = actualNativeSolution .upper ∧
      nativeTransform (family 0) = actualNativeSolution .lower := by
  rw [family_one_eq_actualNativePI_upper, family_zero_eq_actualNativePI_lower]
  exact ⟨rfl, rfl⟩

/-- The original ordered PI difference is the negative-Borel-angle sum
minus the positive-Borel-angle sum, times the original q^2. This is an exact
real-tail identity, not a jump asymptotic or numerical Stokes theorem. -/
theorem ordered_family_difference_laplace (φ : ℝ) (hφ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    ∃ R : ℝ, 0 < R ∧ ∀ ξ : ℝ, R ≤ ξ →
      family 1 (coordinate (ξ : ℂ)) - family 0 (coordinate (ξ : ℂ)) =
        fifthRoot (ξ : ℂ) ^ 2 *
          (laplaceAlong slitBorelH (-φ) ξ - laplaceAlong slitBorelH φ ξ) := by
  obtain ⟨R, hR, hu⟩ := actualNativeSolution_original_ray .upper φ hφ hφπ
  obtain ⟨T, _hT, hl⟩ := actualNativeSolution_original_ray .lower φ hφ hφπ
  refine ⟨max R T, lt_max_of_lt_left hR, ?_⟩
  intro ξ hξ
  have hu' : nativeTransform (family 1) (ξ : ℂ) = laplaceAlong slitBorelH (-φ) ξ := by
    rw [native_family_sides.1]
    simpa only [sideSign, one_mul, neg_one_mul] using hu ξ ((le_max_left _ _).trans hξ)
  have hl' : nativeTransform (family 0) (ξ : ℂ) = laplaceAlong slitBorelH φ ξ := by
    rw [native_family_sides.2]
    simpa only [sideSign, neg_one_mul, neg_neg, one_mul] using hl ξ ((le_max_right _ _).trans hξ)
  rw [← nativeTransform_reconstruct (family 1) (ξ : ℂ),
    ← nativeTransform_reconstruct (family 0) (ξ : ℂ), hu', hl']
  ring

end WP.Analysis.PainleveAdjacentActual
