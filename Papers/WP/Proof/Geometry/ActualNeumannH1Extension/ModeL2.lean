import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.TraceParseval

/-! L2 orthogonality for the actual radial Fourier modes on the unweighted
period-one cell. All norms and inner products are the genuine Lebesgue L2
ones; summability is deduced from the exact radial square integrals. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace WP.V5.Stage1.FermiCollar

def modeCellMeasure (lo hi : ℝ) : Measure (ℝ × ℝ) :=
  volume.restrict (Ioo lo hi ×ˢ Icc (0 : ℝ) 1)

theorem continuous_memLp_modeCell (lo hi : ℝ) (f : (ℝ × ℝ) → ℂ)
    (hf : Continuous f) : MemLp f 2 (modeCellMeasure lo hi) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact ((hf.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _))

theorem continuous_cylinderMode (k : ℤ) (u : ℝ → ℂ) (hu : Continuous u) :
    Continuous (cylinderMode k u) :=
  (hu.comp continuous_fst).mul ((continuous_circleMode k).comp continuous_snd)

def modeL2 (lo hi : ℝ) (k : ℤ) (u : ℝ → ℂ) (hu : Continuous u) :
    Lp ℂ 2 (modeCellMeasure lo hi) :=
  (continuous_memLp_modeCell lo hi _ (continuous_cylinderMode k u hu)).toLp _

theorem modeL2_inner (lo hi : ℝ) (i j : ℤ) (u v : ℝ → ℂ)
    (hu : Continuous u) (hv : Continuous v) :
    inner ℂ (modeL2 lo hi i u hu) (modeL2 lo hi j v hv) =
      (∫ r in Ioo lo hi, conj (u r) * v r) * (if i = j then 1 else 0) := by
  rw [L2.inner_def]
  have heq : (fun p => inner ℂ (modeL2 lo hi i u hu p) (modeL2 lo hi j v hv p)) =ᵐ[
      modeCellMeasure lo hi] fun p =>
        (conj (u p.1) * v p.1) * (conj (circleMode i p.2) * circleMode j p.2) := by
    filter_upwards [(continuous_memLp_modeCell lo hi _
        (continuous_cylinderMode i u hu)).coeFn_toLp,
      (continuous_memLp_modeCell lo hi _
        (continuous_cylinderMode j v hv)).coeFn_toLp] with p hp hq
    change _ = _ at hp hq
    rw [RCLike.inner_apply']
    rw [show modeL2 lo hi i u hu p = cylinderMode i u p from hp,
      show modeL2 lo hi j v hv p = cylinderMode j v p from hq]
    simp only [cylinderMode, map_mul]
    ring
  rw [integral_congr_ae heq]
  unfold modeCellMeasure
  rw [Measure.volume_eq_prod]
  change (∫ p in Ioo lo hi ×ˢ Icc (0 : ℝ) 1,
    (fun r => conj (u r) * v r) p.1 *
      (fun theta => conj (circleMode i theta) * circleMode j theta) p.2
        ∂volume.prod volume) = _
  rw [setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun r => conj (u r) * v r)
    (fun theta => conj (circleMode i theta) * circleMode j theta)
    (Ioo lo hi) (Icc (0 : ℝ) 1)]
  have hc : (∫ theta in Icc (0 : ℝ) 1,
      conj (circleMode i theta) * circleMode j theta) = if i = j then 1 else 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact integral_circleMode_pair i j
  rw [hc]

theorem modeL2_norm_sq (lo hi : ℝ) (k : ℤ) (u : ℝ → ℂ) (hu : Continuous u) :
    ‖modeL2 lo hi k u hu‖ ^ 2 = ∫ r in Ioo lo hi, ‖u r‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, modeL2_inner]
  simp only [ite_true, mul_one]
  change (∫ r in Ioo lo hi, conj (u r) * u r).re = _
  have hr : Integrable (fun r => conj (u r) * u r) (volume.restrict (Ioo lo hi)) :=
    ((Complex.continuous_conj.comp hu).mul hu).continuousOn.integrableOn_compact
      isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  change Complex.reCLM (∫ r in Ioo lo hi, conj (u r) * u r) = _
  rw [← Complex.reCLM.integral_comp_comm hr]
  apply integral_congr_ae
  filter_upwards with r
  rw [Complex.conj_mul']
  change ((‖u r‖ : ℂ) ^ 2).re = ‖u r‖ ^ 2
  norm_cast


/-- A normal Hilbert-space orthogonal-series argument, applied below to the
literal cylinder modes. Zero modes or zero coefficient vectors are allowed. -/
theorem summable_of_pairwise_orthogonal {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (f : ι → E) (horth : Pairwise (fun i j => inner ℂ (f i) (f j) = 0))
    (hs : Summable (fun i => ‖f i‖ ^ 2)) : Summable f := by
  let V : ι → Submodule ℂ E := fun i => Submodule.span ℂ {f i}
  have hV : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ) := by
    apply OrthogonalFamily.of_pairwise
    intro i j hij
    change Submodule.span ℂ {f i} ⟂ Submodule.span ℂ {f j}
    rw [Submodule.isOrtho_span]
    intro x hx y hy
    simp only [mem_singleton_iff] at hx hy
    subst x
    subst y
    exact horth hij
  have ht := (hV.summable_iff_norm_sq_summable
    (fun i => (⟨f i, Submodule.subset_span (mem_singleton (f i))⟩ : V i))).mpr hs
  exact ht

theorem cylinder_modes_summable_L2 (lo hi : ℝ) (u : ℤ → ℝ → ℂ)
    (hu : ∀ k, Continuous (u k))
    (hs : Summable (fun k => ∫ r in Ioo lo hi, ‖u k r‖ ^ 2)) :
    Summable (fun k => modeL2 lo hi k (u k) (hu k)) := by
  apply summable_of_pairwise_orthogonal
  · intro i j hij
    rw [modeL2_inner, ite_eq_right hij, mul_zero]
  · simpa only [modeL2_norm_sq] using hs

end WP.V5.Stage1.FermiCollar
