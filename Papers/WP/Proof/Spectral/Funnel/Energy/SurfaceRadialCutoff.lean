import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelMassDecay

/-! The original radial multiplier on the genuine physical quotient end,
and the exact retained L² mass denominator in (K.16). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory Function Filter WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Construct the radial multiplier on the actual quotient from the
half-open physical funnel cell. Outside its image the multiplier is one. -/
def actualFunnelRadialCutoff (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (χ : ℝ → ℝ) :
    ActualPDE.Surface Γ → ℝ :=
  let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
  let S := Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1
  Function.extend (fun p : S => OrbitSurface.projection Γ (e p.val))
    (fun p : S => χ p.val.1) (fun _ => 1)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The physical radial multiplier has the specified value throughout
the open outward Fermi half-plane. This includes the angular seam. -/
theorem actualFunnelRadialCutoff_pullback
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (χ : ℝ → ℝ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (z : ℍ) (hz : 0 < (axialFermiChart (γ : SL(2, ℝ)) hγ z).1) :
    actualFunnelRadialCutoff Γ γ hγ χ (OrbitSurface.projection Γ z) =
      χ (axialFermiChart (γ : SL(2, ℝ)) hγ z).1 := by
  let e := axialFermiChart (γ : SL(2, ℝ)) hγ
  let S := Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1
  let p (x : S) := OrbitSurface.projection Γ (e.symm x.val)
  let f (x : S) := χ x.val.1
  have hpI : Injective p := by
    intro x y hxy
    apply Subtype.ext (e.symm.injective _)
    exact hinj ⟨_, x.property, rfl⟩ ⟨_, y.property, rfl⟩ hxy
  let n : ℤ := -⌊(e z).2⌋
  let z' := (γ ^ n : Γ) • z
  have hz' : e z' = ((e z).1, (e z).2 + (n : ℝ)) :=
    axialFermiChart_zpow (γ : SL(2, ℝ)) hγ n z
  have hθ : (e z).2 + (n : ℝ) ∈ Ico (0 : ℝ) 1 := by
    dsimp only [n]
    rw [Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (e z).2], by linarith [Int.lt_floor_add_one (e z).2]⟩
  have hS : e z' ∈ S := by rw [hz']; exact ⟨hz, hθ⟩
  let x : S := ⟨e z', hS⟩
  have hp : p x = OrbitSurface.projection Γ z := by
    change OrbitSurface.projection Γ (e.symm (e z')) = _
    rw [e.symm_apply_apply]
    exact OrbitSurface.projection_smul Γ (γ ^ n) z
  have h := hpI.extend_apply f (fun _ => 1) x
  change actualFunnelRadialCutoff Γ γ hγ χ (p x) = χ (e z').1 at h
  rw [hp, hz'] at h
  exact h

/-- The mass of the actual physical radial cut retains at least the
whole-surface mass minus the sharp tail loss. The corresponding L² vector
therefore exists on the same original quotient. -/
theorem actual_funnel_cutoff_square_mass
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1 / 4 - k ^ 2) u) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (R : ℝ) (hR : 0 ≤ R)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (hBound : ∀ r, |χ r| ≤ 1)
    (hNear : ∀ r ≤ R, χ r = 1)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let T := actualFunnelRadialCutoff Γ γ hγ χ
    let w (z : ActualPDE.Surface Γ) := T z • u z
    MemLp w 2 (OrbitSurface.area Γ) ∧
      (1 - Real.exp (-2 * k * R)) * (∫ z, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) ≤
        ∫ z, ‖w z‖ ^ 2 ∂OrbitSurface.area Γ := by
  dsimp only
  let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
  let S := Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1
  let p (x : S) := OrbitSurface.projection Γ (e x.val)
  let f (x : S) := χ x.val.1
  let T := actualFunnelRadialCutoff Γ γ hγ χ
  let w (z : ActualPDE.Surface Γ) := T z • u z
  let μ := OrbitSurface.area Γ
  let tail := OrbitSurface.projection Γ '' (e '' (Ioi R ×ˢ Ico (0 : ℝ) 1))
  have hS : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ico
  have hpC : Continuous p :=
    (OrbitSurface.continuous_projection Γ).comp (e.continuous.comp continuous_subtype_val)
  have hpI : Injective p := by
    intro x y hxy
    apply Subtype.ext (e.injective _)
    exact hinj ⟨_, x.property, rfl⟩ ⟨_, y.property, rfl⟩ hxy
  have hpE : MeasurableEmbedding p := by
    refine ⟨hpI, hpC.measurable, ?_⟩
    intro A hA
    have hh := (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hA
    have hImg := hh.image_of_continuousOn_injOn
      ((OrbitSurface.continuous_projection Γ).comp e.continuous).continuousOn (by
        intro x hx y hy hxy
        obtain ⟨x', _, rfl⟩ := hx
        obtain ⟨y', _, rfl⟩ := hy
        exact congrArg Subtype.val (hpI hxy))
    rwa [Set.image_image] at hImg
  have hT : Measurable T := hpE.measurable_extend
    (hχ.measurable.comp (measurable_fst.comp measurable_subtype_coe)) measurable_const
  have hTp (x : S) : T (p x) = f x := hpI.extend_apply f (fun _ => 1) x
  have hTout (z : ActualPDE.Surface Γ) (hz : z ∉ range p) : T z = 1 :=
    Function.extend_apply' f (fun _ => 1) z hz
  have hTbound (z : ActualPDE.Surface Γ) : ‖T z‖ ≤ 1 := by
    by_cases hz : z ∈ range p
    · obtain ⟨x, rfl⟩ := hz
      rw [hTp, Real.norm_eq_abs]
      exact hBound x.val.1
    · simp [hTout z hz]
  have hTfix (z : ActualPDE.Surface Γ) (hz : z ∉ tail) : T z = 1 := by
    by_cases h : z ∈ range p
    · obtain ⟨x, rfl⟩ := h
      rw [hTp]
      apply hNear
      by_contra! hr
      exact hz ⟨e x.val, ⟨x.val, ⟨hr, x.property.2⟩, rfl⟩, rfl⟩
    · exact hTout z h
  have hM : AEStronglyMeasurable w μ := hT.aestronglyMeasurable.smul hu.1.2.aestronglyMeasurable
  have huL : Integrable (fun z => ‖u z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.1.2.aestronglyMeasurable).mp hu.1.2
  have hwL : Integrable (fun z => ‖w z‖ ^ 2) μ := by
    apply huL.mono' (hM.norm.pow 2)
    filter_upwards with z
    change ‖‖w z‖ ^ 2‖ ≤ ‖u z‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖T z • u z‖ ^ 2 ≤ _
    rw [norm_smul, mul_pow]
    have he := pow_le_pow_left₀ (norm_nonneg _) (hTbound z) 2
    simpa only [one_pow, one_mul] using mul_le_mul_of_nonneg_right he (sq_nonneg ‖u z‖)
  have hti : InjOn (OrbitSurface.projection Γ) (e '' (Ioi R ×ˢ Ico (0 : ℝ) 1)) :=
    hinj.mono (image_mono (prod_mono (Ioi_subset_Ioi hR) (Subset.refl _)))
  have ht : MeasurableSet tail :=
    (e.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_Ioi.prod measurableSet_Ico)).image_of_continuousOn_injOn
      (OrbitSurface.continuous_projection Γ).continuousOn hti
  have hEq : (∫ z in tailᶜ, ‖w z‖ ^ 2 ∂μ) = ∫ z in tailᶜ, ‖u z‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ht.compl] with z hz
    change ‖T z • u z‖ ^ 2 = _
    rw [hTfix z hz, one_smul]
  have hWeak : (∫ z in tailᶜ, ‖w z‖ ^ 2 ∂μ) ≤ ∫ z, ‖w z‖ ^ 2 ∂μ :=
    integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => sq_nonneg _) hwL
  rw [hEq] at hWeak
  have hSplit := integral_add_compl ht huL
  have hTail := actual_funnel_halfLine_mass_decay_of_injective_cell Γ u k hk hu γ hγ 0 R hR hinj
  dsimp only at hTail
  rw [zero_add] at hTail
  refine ⟨(memLp_two_iff_integrable_sq_norm hM).mpr hwL, ?_⟩
  change (1 - Real.exp (-2 * k * R)) * (∫ z, ‖u z‖ ^ 2 ∂μ) ≤ ∫ z, ‖w z‖ ^ 2 ∂μ
  rw [sub_mul, one_mul]
  linarith

end WP.V5.Spectral.FunnelModes
