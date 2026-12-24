import Papers.WP.Proof.External.Classical.ActualSeamQuotientUnfolding
import Papers.WP.Proof.External.Classical.ActualFourMarkedPositiveChannels

/-! Unfold the two dimension-one gap identities on a measured quotient.
Finite multiplicities arise from the seam stabilizers, with the same
choice of half-open physical period in both topological types. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.GenuineChildCut
open Set MeasureTheory OneBoundary
open scoped ENNReal

variable {K X Q : Type*} [Group K] [Countable K] [MulAction K X]
    [MeasurableSpace X] [MeasurableSpace Q] {μ : Measure X} {ν : Measure Q}

private theorem one_edge_integral (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in {x : Fin 1 → ℝ | ∀ j, 0 < x j}, f (x 0) * ∏ j : Fin 1, ENNReal.ofReal (x j)) =
      ∫⁻ t in Ioi (0 : ℝ), f t * ENNReal.ofReal t := by
  simpa only [Fin.prod_univ_one] using original_one_edge_positive_coordinate_lintegral
    (fun t => f t * ENNReal.ofReal t)

/-- On the once-holed torus the gap sum has no prefactor. The two sheets
of the marked seam stabilizer account for the factor one half. -/
theorem oneHoled_mass_of_seam_orbit (A : SeamQuotient K μ ν)
    {H : Subgroup K} (C : SeamChart μ H 2) (L : ℝ)
    (hgap : ∀ x : X, (∑' c : K ⧸ H, ENNReal.ofReal
      (fourMarkedNormalizedGap L 0 (2 * (C.coord (c.out⁻¹ • x)).1))) = 1) :
    ν univ = ∫⁻ x in {x : Fin 1 → ℝ | ∀ j, 0 < x j},
      ENNReal.ofReal (originalOneHoledHalfGap L (x 0)) *
        ∏ j : Fin 1, ENNReal.ofReal (x j) := by
  let f := fun t => ENNReal.ofReal (fourMarkedNormalizedGap L 0 (2 * t))
  have hf : Measurable f :=
    ((fourMarkedNormalizedGap_measurable L 0).comp
      (measurable_const.mul measurable_id)).ennreal_ofReal
  have hu := seam_orbit_integral A C (by decide) f hf
  unfold f at hu
  simp_rw [hgap] at hu
  rw [one_edge_integral (fun t => ENNReal.ofReal (originalOneHoledHalfGap L t))]
  simp only [lintegral_const, one_mul] at hu
  rw [hu]
  apply lintegral_congr
  intro t
  rw [originalOneHoledHalfGap, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num [div_eq_mul_inv]

/-- The three distinct seam orbits on a four-marked sphere each have
one sheet. No choice of an ordering of the internal twist is used. -/
theorem fourMarked_mass_of_seam_orbits (A : SeamQuotient K μ ν)
    (H : Fin 3 → Subgroup K) (C : ∀ i, SeamChart μ (H i) 1) (L : Fin 4 → ℝ)
    (hgap : ∀ x : X, (∑ i : Fin 3, ∑' c : K ⧸ H i, ENNReal.ofReal
      (fourMarkedNormalizedGap (L 0) (L i.succ) ((C i).coord (c.out⁻¹ • x)).1)) = 1) :
    ν univ = ∑ i : Fin 3, fourMarkedChannelMass (L 0) (L i.succ) := by
  let f := fun i : Fin 3 => fun t => ENNReal.ofReal
    (fourMarkedNormalizedGap (L 0) (L i.succ) t)
  have hf (i : Fin 3) : Measurable (f i) :=
    (fourMarkedNormalizedGap_measurable _ _).ennreal_ofReal
  let G (i : Fin 3) (q : Q) := ∑' c : K ⧸ H i,
    f i ((C i).coord (c.out⁻¹ • A.sectionMap q)).1
  have hm (i : Fin 3) : Measurable (G i) := by
    let _ : Countable (K ⧸ H i) :=
      (QuotientGroup.mk_surjective (s := H i)).countable
    exact Measurable.tsum fun c : K ⧸ H i => (hf i).comp
      ((C i).measure.measurable.fst.comp ((A.invariant c.out⁻¹).measurable.comp A.section_meas))
  calc
    _ = ∫⁻ q, ∑ i, G i q ∂ν := by
      have ht (q : Q) : ∑ i, G i q = 1 := hgap (A.sectionMap q)
      simp_rw [ht]
      simp
    _ = ∑ i, ∫⁻ q, G i q ∂ν := by
      simpa only [tsum_fintype] using lintegral_tsum (μ := ν) (fun i => (hm i).aemeasurable)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      refine (seam_orbit_integral A (C i) (by decide) (f i) (hf i)).trans ?_
      simp only [Nat.cast_one, inv_one, mul_one]
      exact (one_edge_integral (f i)).symm

end WP.V5.GenuineChildCut
