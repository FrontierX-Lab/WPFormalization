import Papers.WP.Proof.V5.ShortCurves.Proofs.Nonstar.FiberRate

noncomputable section
universe u v w z
namespace WP.V5.Stage1.ShortNonstar
open Set Filter MeasureTheory RandomGeometry WP.External
open scoped Topology BigOperators

/-- Full labeled budget groups satisfy the explicit PC7 density bound and
O(1/n) rate, with constants chosen before the cusp sequence. -/
theorem nonstar_budget_fiber_explicit_rate
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    (r : ℕ) (k : Fin r → ℕ) (lo hi : Fin r → ℝ)
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i ≤ hi i) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ → ℕ,
      Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop →
      ∀ᶠ g : ℕ in atTop, ∀ hg : 2 ≤ g, ∀ a : ℕ, a ≤ ∑ i,k i →
        ∀ d : ℕ, d < r →
          budgetFiberSum T g (n g) r k (by omega) a d
            (generalPlanarStarScaledWindows r (primitivePlanarEffectiveScale g (n g)) lo hi) ≤
              C₁*densityPower (n g : ℝ) (primitiveSaddleX g (n g)) r a d ∧
          C₁*densityPower (n g : ℝ) (primitiveSaddleX g (n g)) r a d ≤ C₂/(n g : ℝ) := by
  let K := ∑ i,k i
  let t : ℝ := 1+∑ i,hi i
  have ht : 0 < t := window_cap_pos r lo hi hlo hhi
  let C₁ := nonstarConstant P r K t
  have hC₁ : 0 < C₁ := nonstarConstant_pos P r K t ht
  let D : ℝ := max 1 xCritical
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C₁,C₁*D^K,hC₁,mul_pos hC₁ (pow_pos hD K),?_⟩
  intro n hn
  have hnLarge := pants_fast_cusps_tendsto_atTop n hn
  have hvolume := finite_shift_volume_upper P K n hnLarge
  have hlength := primitive_planar_rescaled_length_tendsto_zero n hn t
  filter_upwards [eventually_ge_atTop (2 : ℕ),hnLarge.eventually_ge_atTop (max 2 (K+1)),
    hvolume,hlength.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with g hg hng hvg hlg
  intro _hg a ha d hd
  have hn2 : 2 ≤ n g := (le_max_left _ _).trans hng
  have hnK : K < n g := by have := (le_max_right _ _).trans hng; omega
  have hx := general_planar_saddle_mem g (n g) (by omega) hn2
  have hN : 1 ≤ (n g : ℝ) := by exact_mod_cast (show 1 ≤ n g by omega)
  have hB : 0 ≤ densityPower (n g : ℝ) (primitiveSaddleX g (n g)) r a d :=
    densityPower_nonneg _ _ (by linarith) hx.1.le r a d
  have hu := densityPower_upper (n g : ℝ) (primitiveSaddleX g (n g)) hN
    hx.1.le hx.2.le r a d K hd ha
  refine ⟨?_,?_⟩
  · by_cases hb : r+d ≤ a
    · exact nonstar_fiber_prefactor_bound T g (n g) r k hg hnK hn2 a d ha hb t ht
        (generalPlanarStarScaledWindows r (primitivePlanarEffectiveScale g (n g)) lo hi)
        (scaled_windows_subset r _ lo hi hlo hhi) hlg.le
        (hvg (a-d) (by dsimp [K] at *; omega))
    · rw [budgetFiberSum, generalPlanarRemainder_fiber_empty T (by omega) a d hb,
        Finset.sum_empty]
      exact mul_nonneg hC₁.le hB
  · convert mul_le_mul_of_nonneg_left hu hC₁.le using 1
    ring

/-- The whole original individual-cut public statement follows from the
stronger actual labeled-budget bound, retaining every original quantifier. -/
theorem nonstar_cut_explicit_rate_proved
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (_MI : MirzakhaniIntegration G H T)
    (r : ℕ) (k : Fin r → ℕ) (_hk : ∀ i, 2 ≤ k i)
    (lo hi : Fin r → ℝ) (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i ≤ hi i) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ → ℕ,
      Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop →
      ∀ᶠ g : ℕ in atTop, ∀ hg : 2 ≤ g,
        ∀ o : GeneralPlanarRemainderOrbit T g (n g) r k,
          let a := generalPlanarOrbitCusps T (by omega : 1 ≤ g) o.val
          let d := generalPlanarOrbitDegree T (by omega : 1 ≤ g) o.val
          let x := primitiveSaddleX g (n g)
          let B := (n g : ℝ)^((d : ℤ)-(r : ℤ))*x^(a-d-r)
          generalPlanarRemainderMomentTerm T o
            (generalPlanarStarScaledWindows r (primitivePlanarEffectiveScale g (n g)) lo hi) ≤ C₁*B ∧
          C₁*B ≤ C₂/(n g : ℝ) := by
  classical
  obtain ⟨C₁,C₂,hC₁,hC₂,hbound⟩ := nonstar_budget_fiber_explicit_rate T r k lo hi hlo hhi
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  intro n hn
  filter_upwards [hbound n hn,(pants_fast_cusps_tendsto_atTop n hn).eventually_ge_atTop 1]
    with g hbg hng
  intro hg o
  let a := generalPlanarOrbitCusps T (by omega : 1 ≤ g) o.val
  let d := generalPlanarOrbitDegree T (by omega : 1 ≤ g) o.val
  let I := generalPlanarStarScaledWindows r (primitivePlanarEffectiveScale g (n g)) lo hi
  have ha : a ≤ ∑ i,k i := generalPlanarOrbit_cusps_upper T (by omega) o.val
  have hd : d < r := generalPlanarRemainder_degree_lt T (by omega) o
  have hb := hbg hg a ha d hd
  have hsingle : generalPlanarRemainderMomentTerm T o I ≤
      budgetFiberSum T g (n g) r k (by omega) a d I := by
    unfold budgetFiberSum
    apply Finset.single_le_sum
      (f:=fun o' : GeneralPlanarRemainderOrbit T g (n g) r k => generalPlanarRemainderMomentTerm T o' I)
      (a:=o)
    · intro o' _ho'
      exact generalPlanarRemainderMomentTerm_nonneg T hg hng o' I
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨rfl,rfl⟩
  exact ⟨hsingle.trans hb.1,hb.2⟩

end WP.V5.Stage1.ShortNonstar
