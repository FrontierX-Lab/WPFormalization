import Papers.WP.Proof.Coefficients.V5DenseCapRoot.UniformTerms

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.CapRoot
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts WP.External
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CapProductTails
open scoped Topology BigOperators

def capRootError (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (g n a0 c : ℕ) : ℝ :=
  PowerSeries.coeff (n-a0) (capRootSeries P G b p L g c) /
    ((n : ℝ)^(c-1)*primitiveSaddleX g n ^ ((a0 : ℤ)-(c : ℤ))*
      realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) - capProductValue P G b p L xCritical

/-- Tail removal with arbitrary varying length-box data. -/
theorem actual_cap_root_varying_box (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (Ls : ℕ → ∀ i, Fin (p i) → ℝ)
    (hLs : ∀ g i t, Ls g i t ∈ Icc (0 : ℝ) L0)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (a0 c : ℕ) (hc : c=1 ∨ c=2) :
    Tendsto (fun g => capRootError P G b p (Ls g) g (n g) a0 c) atTop (𝓝 0) := by
  obtain ⟨C,_hC,hcap⟩ := cap_product_real_majorant P G b p hp hp2 L0 hL0
  obtain ⟨D,_hD,hterms⟩ := cap_root_terms_box_bound P G b p hp hp2 L0 hL0 n hn a0 c hc
  let f : ℕ → ℕ → ℝ := fun g j => weightedCapRootTerm P G b p (Ls g) g (n g) a0 c j -
    PowerSeries.coeff j (capProductSeries P G b p (Ls g))*xCritical^j
  have hpoint : ∀ j, Tendsto (fun g => f g j) atTop (𝓝 0) :=
    varying_cap_root_term_difference P G b p hp hp2 L0 hL0 Ls hLs n hn a0 c hc
  have hbound : ∀ᶠ g in atTop, ∀ j, ‖f g j‖ ≤ (D+C)*powerTail (-3/2) j := by
    filter_upwards [hterms] with g hg
    intro j
    have hb := hcap (Ls g) (hLs g) xCritical ⟨Analysis.xCritical_pos_parameter.le,le_refl _⟩ j
    have hbn : ‖PowerSeries.coeff j (capProductSeries P G b p (Ls g))*xCritical^j‖ ≤
        C*powerTail (-3/2) j := by simpa only [Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2
    calc
      _ ≤ ‖weightedCapRootTerm P G b p (Ls g) g (n g) a0 c j‖ +
          ‖PowerSeries.coeff j (capProductSeries P G b p (Ls g))*xCritical^j‖ := norm_sub_le _ _
      _ ≤ D*powerTail (-3/2) j+C*powerTail (-3/2) j := add_le_add (hg _ (hLs g) j) hbn
      _ = _ := by ring
  have hlim := tendsto_tsum_of_dominated_convergence
    ((powerTail_summable (-3/2) (by norm_num)).mul_left (D+C)) hpoint hbound
  simp only [tsum_zero] at hlim
  apply hlim.congr'
  filter_upwards [hterms,eventually_ge_atTop (1 : ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hgi hng
  have hsuma : Summable (fun j => weightedCapRootTerm P G b p (Ls g) g (n g) a0 c j) :=
    Summable.of_norm_bounded ((powerTail_summable (-3/2) (by norm_num)).mul_left D)
      (hg _ (hLs g))
  have hsumb := (cap_product_hasSum P G b p hp hp2 L0 hL0 (Ls g) (hLs g)
    xCritical ⟨Analysis.xCritical_pos_parameter.le,le_refl _⟩).summable
  dsimp only [f,capRootError,capProductValue]
  rw [hsuma.tsum_sub hsumb,← cap_root_coefficient_tsum_identity P G b p (Ls g) g (n g) a0 c hgi hng]

/-- The actual coefficient factorization is uniform on the COMPLETE fixed
boundary box, for c=1 or c=2 and every inherited cusp count including zero.
No boundary convergence, summable-tail, supremum or target error is a premise. -/
theorem actual_cap_root_uniform_box (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (a0 c : ℕ) (hc : c=1 ∨ c=2) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ g in atTop, ∀ L : ∀ i, Fin (p i) → ℝ,
      (∀ i t, L i t ∈ Icc (0 : ℝ) L0) → |capRootError P G b p L g (n g) a0 c| ≤ η := by
  classical
  by_contra hnot
  have hbad : ∃ᶠ g in atTop, ∃ L : ∀ i, Fin (p i) → ℝ,
      (∀ i t, L i t ∈ Icc (0 : ℝ) L0) ∧ η < |capRootError P G b p L g (n g) a0 c| := by
    simpa only [not_forall,not_imp,not_le,exists_prop] using not_eventually.mp hnot
  have hex : ∀ g : ℕ, ∃ L : ∀ i, Fin (p i) → ℝ,
      (∀ i t, L i t ∈ Icc (0 : ℝ) L0) ∧
      ((∃ J : ∀ i, Fin (p i) → ℝ, (∀ i t, J i t ∈ Icc (0 : ℝ) L0) ∧
        η < |capRootError P G b p J g (n g) a0 c|) →
        η < |capRootError P G b p L g (n g) a0 c|) := by
    intro g
    by_cases h : ∃ J : ∀ i, Fin (p i) → ℝ, (∀ i t, J i t ∈ Icc (0 : ℝ) L0) ∧
        η < |capRootError P G b p J g (n g) a0 c|
    · obtain ⟨L,hL,hfail⟩ := h
      exact ⟨L,hL,fun _ => hfail⟩
    · exact ⟨fun _ _ => 0,fun _ _ => ⟨le_refl 0,hL0⟩,fun h' => (h h').elim⟩
  choose Ls hLs hLs_bad using hex
  have ht := actual_cap_root_varying_box P G b p hp hp2 L0 hL0 Ls hLs n hn a0 c hc
  have hclose := Metric.tendsto_nhds.mp ht η hη
  obtain ⟨g,hg,hcl⟩ := (hbad.and_eventually hclose).exists
  have hlt : |capRootError P G b p (Ls g) g (n g) a0 c| < η := by
    simpa only [Real.dist_eq,sub_zero] using hcl
  exact (not_lt_of_ge hlt.le) (hLs_bad g hg)

end WP.V5.Stage1.CapRoot
