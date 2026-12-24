import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspTailEnergy

/-! Rayleigh comparison to the compact interior before using the Dirichlet
Cheeger inequality. Both Rayleigh quotients use the actual weak energy. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace WP.V5.Stage1.DenseCuspZero

open Filter Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Local.Representation WP.V5.Local.WPSource
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "area" => ActualPDE.surfaceArea Γ

private theorem squareMass_univ_lt_top {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 area) :
    squareMass f univ < ⊤ := by
  have hi := hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  unfold squareMass
  rw [Measure.restrict_univ, lt_top_iff_ne_top]
  exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)).mpr hi

private theorem squareMass_univ_eq_zero {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 area) :
    squareMass f univ = 0 ↔ hf.toLp f = 0 := by
  unfold squareMass
  rw [Measure.restrict_univ, lintegral_eq_zero_iff' (hf.aemeasurable.norm.pow_const (2 : ℕ)).ennreal_ofReal]
  have hf₀ : MemLp (0 : ActualPDE.Surface Γ → ℂ) 2 area := MemLp.zero
  rw [show (0 : ActualPDE.L2Space Γ) = hf₀.toLp 0 by simp, MemLp.toLp_eq_toLp_iff]
  constructor
  · intro h
    filter_upwards [h] with x hx
    change ENNReal.ofReal (‖f x‖ ^ 2) = 0 at hx
    have hzero : ‖f x‖ = 0 := by
      have hle := ENNReal.ofReal_eq_zero.mp hx
      nlinarith [sq_nonneg ‖f x‖]
    exact norm_eq_zero.mp hzero
  · intro h
    filter_upwards [h] with x hx
    simp [show f x = 0 from hx]

/-- The Rayleigh bottom over compactly supported weak functions in the
interior of the actual truncated core, extended by zero to the original
surface. This is the variational domain needed by the cutoff comparison. -/
def compactCoreRayleigh (M : Set (ActualPDE.Surface Γ)) : ℝ≥0∞ :=
  ⨅ (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 area),
    ⨅ (_ : hf.toLp f ≠ 0) (_ : weakEnergy Γ f < ⊤) (_ : HasCompactSupport f)
      (_ : tsupport f ⊆ interior M), weakEnergy Γ f / squareMass f univ

private theorem compactCore_mass_le_energy (M : Set (ActualPDE.Surface Γ))
    {v : ActualPDE.Surface Γ → ℂ} (hv : MemLp v 2 area) (he : weakEnergy Γ v < ⊤)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ interior M) :
    min 1 (compactCoreRayleigh M) * squareMass v univ ≤ weakEnergy Γ v := by
  by_cases hz : hv.toLp v = 0
  · rw [(squareMass_univ_eq_zero hv).2 hz, mul_zero]
    exact zero_le
  · have hne : squareMass v univ ≠ 0 := fun h => hz ((squareMass_univ_eq_zero hv).1 h)
    apply (ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl (squareMass_univ_lt_top hv).ne)).mp
    apply (min_le_right _ _).trans
    exact iInf_le_of_le v (iInf_le_of_le hv (iInf_le_of_le hz (iInf_le_of_le he
      (iInf_le_of_le hc (iInf_le_of_le hs le_rfl)))))

/-- The R.2 variational transfer from the tail mass inequality to the
compact core. The geometric cutoff is produced above. -/
theorem eta_ge_coreRayleigh_of_tail_mass : ∃ B : ℝ, 0 < B ∧ ∀
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (C : Cusps.CuspAtlas Δ), OrbitSurface.area Δ univ ≠ ⊤ →
    ∀ b : ℝ, 0 < b → b * Real.exp 1 < 2 * Real.sinh (1 / 4) →
    ∀ K : ℝ≥0∞, K < ⊤ →
    (∀ f : ActualPDE.Surface Δ → ℂ, MemLp f 2 (ActualPDE.surfaceArea Δ) →
      weakEnergy Δ f < ⊤ → HasZeroTailMeans C b f →
        squareMass f (parabolicThinPart Δ (circumferenceDepth b)) ≤ K * weakEnergy Δ f) →
    let M := deepParabolicTruncation Δ (circumferenceDepth (b / 2))
    min 1 (compactCoreRayleigh M) / (2 + (ENNReal.ofReal (2 * B ^ 2) + 1) * K) ≤ eta C b := by
  obtain ⟨B, hB, hcut⟩ := exists_original_weak_core_cutoff
  refine ⟨B, hB, ?_⟩
  intro Δ hdis hfree C hfinite b hb hsmall K hK htail
  dsimp only
  let D := 2 + (ENNReal.ofReal (2 * B ^ 2) + 1) * K
  let M := deepParabolicTruncation Δ (circumferenceDepth (b / 2))
  let α := min 1 (compactCoreRayleigh M)
  have hα : α ≤ 1 := min_le_left _ _
  have hDpos : D ≠ 0 := by
    dsimp [D]
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) le_self_add)
  have hDfin : D ≠ ⊤ := by
    apply ne_of_lt
    exact ENNReal.add_lt_top.mpr ⟨by norm_num,
      ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, by simp⟩) hK⟩
  change α / D ≤ eta C b
  unfold eta
  refine le_iInf fun f => le_iInf fun hf => le_iInf fun hn => le_iInf fun he => le_iInf fun hz => ?_
  obtain ⟨v, hv, hcv, hsv, hmv, hev⟩ := hcut Δ hfinite b hb hsmall f hf he
  have ht := htail f hf he hz
  have hvfin : weakEnergy Δ v < ⊤ := by
    apply hev.trans_lt
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) he,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ht.trans_lt (ENNReal.mul_lt_top hK he))⟩
  have hcore := compactCore_mass_le_energy M hv hvfin hcv hsv
  have hmain : α * squareMass f univ ≤ D * weakEnergy Δ f := calc
    _ ≤ α * (squareMass v univ + squareMass f (parabolicThinPart Δ (circumferenceDepth b))) := by
      gcongr
    _ ≤ weakEnergy Δ v + squareMass f (parabolicThinPart Δ (circumferenceDepth b)) := by
      rw [mul_add]
      apply add_le_add hcore
      calc
        _ ≤ 1 * squareMass f (parabolicThinPart Δ (circumferenceDepth b)) := by gcongr
        _ = _ := one_mul _
    _ ≤ (2 * weakEnergy Δ f + ENNReal.ofReal (2 * B ^ 2) * (K * weakEnergy Δ f)) +
        K * weakEnergy Δ f := by
      exact add_le_add (hev.trans (add_le_add_right (mul_le_mul_of_nonneg_left ht (by positivity)) _)) ht
    _ = _ := by
      dsimp only [D]
      ring
  have hmne : squareMass f univ ≠ 0 := fun h => hn ((squareMass_univ_eq_zero hf).1 h)
  apply (ENNReal.le_div_iff_mul_le (Or.inl hmne) (Or.inl (squareMass_univ_lt_top hf).ne)).2
  calc
    α / D * squareMass f univ = (α * squareMass f univ) / D := by
      simp only [div_eq_mul_inv, mul_right_comm]
    _ ≤ (D * weakEnergy Δ f) / D := ENNReal.div_le_div_right hmain D
    _ = _ := by rw [mul_comm, ENNReal.mul_div_cancel_right hDpos hDfin]

/-- The independent part of R.2 on the same complete original quotient.
The output variational bottom uses actual compactly supported weak tests
inside the circumference-b/2 core. -/
theorem original_eta_ge_compact_core : ∃ B : ℝ, 0 < B ∧ ∀
    {G : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry G n),
    let _ : DiscreteTopology C.lift.group := C.discrete
    let _ : IsCancelSMul C.lift.group ℍ := C.free
    OrbitSurface.area C.lift.group univ ≠ ⊤ → ∀ b : ℝ, 0 < b →
      b * Real.exp 1 < 2 * Real.sinh (1 / 4) →
    PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group) →
    let M := deepParabolicTruncation C.lift.group (circumferenceDepth (b / 2))
    let K := ENNReal.ofReal (b ^ 2 / (4 * Real.pi ^ 2))
    min 1 (compactCoreRayleigh M) / (2 + (ENNReal.ofReal (2 * B ^ 2) + 1) * K) ≤ eta C.atlas b := by
  obtain ⟨B, hB, hcompare⟩ := eta_ge_coreRayleigh_of_tail_mass
  refine ⟨B, hB, ?_⟩
  intro G n C
  dsimp only
  let := C.discrete
  let := C.free
  intro hfinite b hb hsmall hG
  exact hcompare C.lift.group C.atlas hfinite b hb hsmall _ ENNReal.ofReal_lt_top
    (fun _ hf hE hz => actual_zero_mean_tail_mass_le C b hb (depth_of_small_circumference hb hsmall)
      hG hf hE hz)

end WP.V5.Stage1.DenseCuspZero
