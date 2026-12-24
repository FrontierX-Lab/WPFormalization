import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedPants.BoxIntegral

/-! A fixed cusp shift changes the actual compact parameter and boundary
mass by o(1), uniformly along unrestricted density sequences. -/

noncomputable section
namespace WP.V5.Stage1.FixedPants
open Set Filter MeasureTheory Task2.ShortCurves RandomGeometry
open scoped Topology BigOperators

lemma density_parameter_fixed_shift (r : ℕ) (n : ℕ → ℕ)
    (hn : ∀ᶠ g in atTop, r ≤ n g) :
    Tendsto (fun g : ℕ =>
      |densityY (((n g-r : ℕ) : ℝ)/g)-densityY ((n g : ℝ)/g)|) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    (tendsto_const_div_atTop_nhds_zero_nat ((Real.pi^2/2)*(r : ℝ)))
  filter_upwards [hn,eventually_ge_atTop (1 : ℕ)] with g hng hg
  have hgR : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hl : 0 ≤ (((n g-r : ℕ) : ℝ)/g) := by positivity
  have hm : 0 ≤ ((n g : ℝ)/g) := by positivity
  have hb := Analysis.volume_profile_densityY_weighted_difference _ _ hl hm
  have hd : |(((n g-r : ℕ) : ℝ)/g)-((n g : ℝ)/g)| = (r : ℝ)/g := by
    rw [Nat.cast_sub hng]
    have he : ((n g : ℝ)-(r : ℝ))/g-(n g : ℝ)/g = -(r : ℝ)/g := by ring
    rw [he, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg r), abs_of_pos hgR]
  have hden : 1 ≤ 1+min (((n g-r : ℕ) : ℝ)/g) ((n g : ℝ)/g) :=
    le_add_of_nonneg_right (le_min hl hm)
  calc
    _ ≤ (Real.pi^2/2)*|(((n g-r : ℕ) : ℝ)/g)-((n g : ℝ)/g)| :=
      hb.trans (div_le_self (by positivity) hden)
    _ = _ := by rw [hd]; ring

lemma pantsBoundaryMass_fixed_shift_sub (r : ℕ) (n : ℕ → ℕ)
    (hn : ∀ᶠ g in atTop, r ≤ n g) (L : ℝ) :
    Tendsto (fun g : ℕ =>
      pantsBoundaryMass (densityY (((n g-r : ℕ) : ℝ)/g)) L -
        pantsBoundaryMass (densityY ((n g : ℝ)/g)) L) atTop (𝓝 0) := by
  have hUC := CompactSpace.uniformContinuous_of_continuous (pantsBoundaryMass_continuous L)
  have hd := density_parameter_fixed_shift r n hn
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδspec⟩ := Metric.uniformContinuous_iff.mp hUC ε hε
  obtain ⟨G,hG⟩ := eventually_atTop.mp (hd.eventually (gt_mem_nhds hδ))
  refine ⟨G,?_⟩
  intro g hg
  have hu := (Analysis.densityY_spec (((n g-r : ℕ) : ℝ)/g) (by positivity)).1
  have hv := (Analysis.densityY_spec ((n g : ℝ)/g) (by positivity)).1
  let u : Icc (0 : ℝ) y₀ := ⟨_,hu.1,hu.2.le⟩
  let v : Icc (0 : ℝ) y₀ := ⟨_,hv.1,hv.2.le⟩
  have hdist : dist u v < δ := by
    simpa only [Subtype.dist_eq, Real.dist_eq] using hG g hg
  have hh := hδspec hdist
  simpa only [Real.dist_eq, sub_zero] using hh

lemma pantsBoundaryMass_fixed_shift_ratio (r : ℕ) (n : ℕ → ℕ)
    (hn : ∀ᶠ g in atTop, r ≤ n g) (L : ℝ) (hL : 0 < L) :
    Tendsto (fun g : ℕ =>
      pantsBoundaryMass (densityY (((n g-r : ℕ) : ℝ)/g)) L /
        pantsBoundaryMass (densityY ((n g : ℝ)/g)) L) atTop (𝓝 1) := by
  have hd := pantsBoundaryMass_fixed_shift_sub r n hn L
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    (by simpa only [Real.norm_eq_abs, abs_zero, zero_div] using hd.norm.div_const (L^2))
  filter_upwards [] with g
  let u := pantsBoundaryMass (densityY (((n g-r : ℕ) : ℝ)/g)) L
  let v := pantsBoundaryMass (densityY ((n g : ℝ)/g)) L
  have hv := (Analysis.densityY_spec ((n g : ℝ)/g) (by positivity)).1
  have hlo : L^2 ≤ v := pantsBoundaryMass_lower _ L ⟨hv.1,hv.2.le⟩ hL.le
  have hvp : 0 < v := pantsBoundaryMass_pos _ L ⟨hv.1,hv.2.le⟩ hL
  have he : u/v-1 = (u-v)/v := by field_simp
  change |u/v-1| ≤ |u-v|/(L^2)
  rw [he, abs_div, abs_of_pos hvp]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hL) hlo

end WP.V5.Stage1.FixedPants
