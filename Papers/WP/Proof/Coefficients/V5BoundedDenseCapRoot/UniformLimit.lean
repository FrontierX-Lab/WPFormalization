import Papers.WP.Proof.Coefficients.V5BoundedDenseCapRoot.Cauchy

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundedCapRoot
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts WP.External
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CapProductTails
open scoped Topology BigOperators

/-- Actual same-G bounded root and cap factorization, with every boundary
length allowed to vary arbitrarily with g in the complete original box. -/
theorem bounded_cap_root_varying_box (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (Ls : ℕ → ∀ i, Fin (p i) → ℝ)
    (hLs : ∀ g i t, Ls g i t ∈ Icc (0 : ℝ) L0)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (a0 c : ℕ) (hc : c=1 ∨ c=2)
    (Rs : ℕ → Fin c → ℝ) (hRs : ∀ g i, Rs g i ∈ Icc (0 : ℝ) L0) :
    Tendsto (fun g => boundedCapRootError P G b p (Ls g) g (n g) a0 c (Rs g)) atTop (𝓝 0) := by
  obtain ⟨C,_hC,hcap⟩ := cap_product_real_majorant P G b p hp hp2 L0 hL0
  obtain ⟨D,_hD,hterms⟩ := bounded_weighted_terms_box_bound P G b p hp hp2 L0 hL0 n hn a0 c hc
  let f : ℕ → ℕ → ℝ := fun g j => boundedWeightedTerm P G b p (Ls g) g (n g) a0 c (Rs g) j -
    PowerSeries.coeff j (capProductSeries P G b p (Ls g))*xCritical^j
  have hpoint : ∀ j, Tendsto (fun g => f g j) atTop (𝓝 0) :=
    bounded_weighted_term_difference P G b p hp hp2 L0 hL0 Ls hLs n hn a0 c hc Rs hRs
  have hbound : ∀ᶠ g in atTop, ∀ j, ‖f g j‖ ≤ (D+C)*powerTail (-3/2) j := by
    filter_upwards [hterms] with g hg
    intro j
    have hb := hcap (Ls g) (hLs g) xCritical ⟨Analysis.xCritical_pos_parameter.le,le_refl _⟩ j
    have hbn : ‖PowerSeries.coeff j (capProductSeries P G b p (Ls g))*xCritical^j‖ ≤
        C*powerTail (-3/2) j := by simpa only [Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2
    calc
      _ ≤ ‖boundedWeightedTerm P G b p (Ls g) g (n g) a0 c (Rs g) j‖ +
          ‖PowerSeries.coeff j (capProductSeries P G b p (Ls g))*xCritical^j‖ := norm_sub_le _ _
      _ ≤ D*powerTail (-3/2) j+C*powerTail (-3/2) j :=
        add_le_add (hg _ (hLs g) _ (hRs g) j) hbn
      _ = _ := by ring
  have hlim := tendsto_tsum_of_dominated_convergence
    ((powerTail_summable (-3/2) (by norm_num)).mul_left (D+C)) hpoint hbound
  simp only [tsum_zero] at hlim
  apply hlim.congr'
  filter_upwards [hterms,eventually_ge_atTop (1 : ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hgi hng
  have hsuma : Summable (fun j => boundedWeightedTerm P G b p (Ls g) g (n g) a0 c (Rs g) j) :=
    Summable.of_norm_bounded ((powerTail_summable (-3/2) (by norm_num)).mul_left D)
      (hg _ (hLs g) _ (hRs g))
  have hsumb := (cap_product_hasSum P G b p hp hp2 L0 hL0 (Ls g) (hLs g)
    xCritical ⟨Analysis.xCritical_pos_parameter.le,le_refl _⟩).summable
  dsimp only [f,boundedCapRootError,capProductValue]
  rw [hsuma.tsum_sub hsumb,← bounded_coefficient_tsum_identity P G b p (Ls g) g (n g) a0 c (Rs g) hgi hng]

/-- Full joint box uniformity for the actual bounded root and actual caps. -/
theorem bounded_cap_root_uniform_box (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (a0 c : ℕ) (hc : c=1 ∨ c=2) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ g in atTop, ∀ L : ∀ i, Fin (p i) → ℝ,
      (∀ i t, L i t ∈ Icc (0 : ℝ) L0) → ∀ R : Fin c → ℝ,
      (∀ i, R i ∈ Icc (0 : ℝ) L0) → |boundedCapRootError P G b p L g (n g) a0 c R| ≤ η := by
  classical
  let T := {z : (∀ i, Fin (p i) → ℝ) × (Fin c → ℝ) //
    (∀ i t, z.1 i t ∈ Icc (0 : ℝ) L0) ∧ (∀ i, z.2 i ∈ Icc (0 : ℝ) L0)}
  let E : ℕ → T → ℝ := fun g z => boundedCapRootError P G b p z.val.1 g (n g) a0 c z.val.2
  have huniform : ∀ᶠ g in atTop, ∀ z : T, |E g z| ≤ η := by
    by_contra hnot
    have hbad : ∃ᶠ g in atTop, ∃ z : T, η < |E g z| := by
      simpa only [not_forall,not_le] using not_eventually.mp hnot
    have hex : ∀ g : ℕ, ∃ z : T, ((∃ z : T, η < |E g z|) → η < |E g z|) := by
      intro g
      by_cases h : ∃ z : T, η < |E g z|
      · obtain ⟨z,hz⟩ := h
        exact ⟨z,fun _ => hz⟩
      · exact ⟨⟨(fun _ _ => 0,fun _ => 0),⟨fun _ _ => ⟨le_refl 0,hL0⟩,fun _ => ⟨le_refl 0,hL0⟩⟩⟩,
          fun h' => (h h').elim⟩
    choose zs hzs using hex
    have ht := bounded_cap_root_varying_box P G b p hp hp2 L0 hL0
      (fun g => (zs g).val.1) (fun g => (zs g).property.1) n hn a0 c hc
      (fun g => (zs g).val.2) (fun g => (zs g).property.2)
    have hclose : ∀ᶠ g in atTop, |E g (zs g)| < η := by
      simpa only [E,Real.dist_eq,sub_zero] using Metric.tendsto_nhds.mp ht η hη
    obtain ⟨g,hg,hcl⟩ := (hbad.and_eventually hclose).exists
    exact (not_lt_of_ge hcl.le) (hzs g hg)
  filter_upwards [huniform] with g hg
  intro L hL R hR
  exact hg (⟨(L,R),hL,hR⟩ : T)

end WP.V5.Stage1.BoundedCapRoot
