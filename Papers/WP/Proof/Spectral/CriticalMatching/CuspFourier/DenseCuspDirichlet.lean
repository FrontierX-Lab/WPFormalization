import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspTailEnergy
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaL2Limit

/-! The zero-extension Dirichlet form of the original compact core. The
ambient smooth form approximation is localized by the actual cusp cutoff. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace WP.V5.Stage1.DenseCuspZero

open Filter MeasureTheory Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.Spectral.RelativeGeodesic
open WP.V5.Local.Representation WP.V5.Local.WPSource
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "area" => ActualPDE.surfaceArea Γ

/-- The zero-extension Dirichlet form domain. The compact-interior smooth
core is completed in the actual weak form norm, with both mass and
weak-energy errors tending to zero. -/
def HasCoreDirichletForm (M : Set (ActualPDE.Surface Γ))
    (f : ActualPDE.Surface Γ → ℂ) : Prop :=
  MemLp f 2 area ∧ weakEnergy Γ f < ⊤ ∧
    ∃ F : ℕ → ActualPDE.Surface Γ → ℂ,
      (∀ n, ActualPDE.IsSmoothSquareIntegrable Γ (F n) ∧
        HasCompactSupport (F n) ∧ tsupport (F n) ⊆ interior M ∧ weakEnergy Γ (F n) < ⊤) ∧
      Tendsto (fun n => squareMass (f - F n) univ) atTop (𝓝 0) ∧
      Tendsto (fun n => weakEnergy Γ (f - F n)) atTop (𝓝 0)

/-- The Dirichlet spectral bottom in Rayleigh form, using the actual
zero-extension form domain on the compact core. -/
def coreDirichletBottom (M : Set (ActualPDE.Surface Γ)) : ℝ≥0∞ :=
  ⨅ (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 area),
    ⨅ (_ : hf.toLp f ≠ 0) (_ : HasCoreDirichletForm M f),
      weakEnergy Γ f / squareMass f univ

private theorem mass_eq_norm_sq {f : ActualPDE.Surface Γ → ℂ}
    (hf : MemLp f 2 area) : squareMass f univ = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  rw [squareMass, Measure.restrict_univ]
  exact l2_square_mass_eq area hf

private theorem squareMass_univ_ne_zero_of_toLp {f : ActualPDE.Surface Γ → ℂ}
    (hf : MemLp f 2 area) (hn : hf.toLp f ≠ 0) : squareMass f univ ≠ 0 := by
  rw [mass_eq_norm_sq hf]
  exact (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))).ne'

private theorem squareMass_univ_ne_top {f : ActualPDE.Surface Γ → ℂ}
    (hf : MemLp f 2 area) : squareMass f univ ≠ ⊤ := by
  rw [mass_eq_norm_sq hf]
  exact ENNReal.ofReal_ne_top

private theorem squareMass_univ_eq_zero_of_toLp {f : ActualPDE.Surface Γ → ℂ}
    (hf : MemLp f 2 area) (hz : hf.toLp f = 0) : squareMass f univ = 0 := by
  simp [mass_eq_norm_sq hf, hz]

/-- The zero extension of the closed Dirichlet form is supported almost
 everywhere in the actual core interior. Its mass on the restricted-area
 domain is exactly its original surface mass. -/
theorem HasCoreDirichletForm.squareMass_interior {M : Set (ActualPDE.Surface Γ)}
    {u : ActualPDE.Surface Γ → ℂ} (hu : HasCoreDirichletForm M u) :
    squareMass u (interior M) = squareMass u univ := by
  obtain ⟨_, _, F, hF, hmass, _⟩ := hu
  let V := (interior M)ᶜ
  have hV : MeasurableSet V := isOpen_interior.measurableSet.compl
  have hle (n : ℕ) : squareMass u V ≤ squareMass (u - F n) univ := by
    calc
      _ = squareMass (u - F n) V := by
        apply setLIntegral_congr_fun hV
        intro x hx
        have h0 : F n x = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => hx ((hF n).2.2.1 h))
        simp only [Pi.sub_apply, h0, sub_zero]
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono_set _ (subset_univ V)) le_rfl
  have hzero : squareMass u V = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hmass hle) bot_le
  unfold squareMass at hzero ⊢
  change (∫⁻ x in (interior M)ᶜ, ENNReal.ofReal (‖u x‖ ^ 2) ∂area) = 0 at hzero
  rw [Measure.restrict_univ]
  have hdecomp := lintegral_add_compl (μ := area) (fun x => ENNReal.ofReal (‖u x‖ ^ 2))
    (A := interior M) isOpen_interior.measurableSet
  rwa [hzero, add_zero] at hdecomp

private theorem upperPlane_weak_density_aemeasurable {g : Plane → ℂ}
    (hg : LocallyIntegrableOn g upperPlane volume) :
    AEMeasurable (fun z : ℍ => g (z.re,z.im)) volume := by
  let m := hg.aestronglyMeasurable.aemeasurable
  refine ⟨(m.mk g) ∘ (fun z : ℍ => (z.re,z.im)),
    m.measurable_mk.comp (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im).measurable, ?_⟩
  have he := (ae_restrict_iff' (isOpen_lt continuous_const continuous_snd).measurableSet).mp m.ae_eq_mk
  filter_upwards [upperHalfPlane_ae_of_plane_ae he] with z hz
  exact hz z.im_pos

private theorem norm_sub_square_young (x y : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ‖x-y‖^2 ≤ (1+ε)*‖x‖^2 + (1+ε⁻¹)*‖y‖^2 := by
  have h := (le_div_iff₀ hε).mpr (show (2*‖x‖*‖y‖ - ε*‖x‖^2)*ε ≤ ‖y‖^2 by
    nlinarith [sq_nonneg (ε*‖x‖ - ‖y‖)])
  calc
    _ ≤ (‖x‖+‖y‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    _ ≤ _ := by
      rw [add_mul,add_mul,one_mul,one_mul,← div_eq_inv_mul]
      nlinarith [h]

theorem weakEnergy_sub_young (u v : ActualPDE.Surface Γ → ℂ)
    (hu : weakEnergy Γ u < ⊤) (hv : weakEnergy Γ v < ⊤) (ε : ℝ) (hε : 0 < ε) :
    weakEnergy Γ (u-v) ≤
      ENNReal.ofReal (1+ε)*weakEnergy Γ u + ENNReal.ofReal (1+ε⁻¹)*weakEnergy Γ v := by
  obtain ⟨gx,gy,huG⟩ := exists_gradient_of_weakEnergy_lt_top hu
  obtain ⟨hx,hy,hvG⟩ := exists_gradient_of_weakEnergy_lt_top hv
  have hup : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hD : IsWeakGradient Γ (u-v) (gx-hx) (gy-hy) := by
    unfold IsWeakGradient
    have he : planeLift Γ (u-v) = planeLift Γ u - planeLift Γ v := by
      funext p
      by_cases hp : 0 < p.2 <;> simp [planeLift,ActualPDE.zeroExtendedLift,hp]
    rw [he]
    exact WP.Spectral.RelativeGeodesic.actual_weakGradientOn_sub hup huG hvG
  rw [weakEnergy_eq_gradientEnergy Γ hD,weakEnergy_eq_gradientEnergy Γ huG,weakEnergy_eq_gradientEnergy Γ hvG]
  let μ := (volume : Measure ℍ).restrict (OrbitSurface.fundamentalDomain Γ)
  let D (a b : Plane → ℂ) (z : ℍ) := z.im^2*(‖a (z.re,z.im)‖^2 + ‖b (z.re,z.im)‖^2)
  have hDNonneg (a b : Plane → ℂ) (z : ℍ) : 0 ≤ D a b z := by dsimp only [D]; positivity
  have hm (a b : Plane → ℂ) (ha : LocallyIntegrableOn a upperPlane volume)
      (hb : LocallyIntegrableOn b upperPlane volume) :
      AEMeasurable (fun z => ENNReal.ofReal (D a b z)) μ := by
    apply AEMeasurable.mono_measure _ Measure.restrict_le_self
    exact ((UpperHalfPlane.continuous_im.measurable.aemeasurable.pow_const _).mul
      (((upperPlane_weak_density_aemeasurable ha).norm.pow_const _).add
        ((upperPlane_weak_density_aemeasurable hb).norm.pow_const _))).ennreal_ofReal
  have huM := hm gx gy huG.2.1 huG.2.2.1
  have hvM := hm hx hy hvG.2.1 hvG.2.2.1
  let a := 1+ε
  let b := 1+ε⁻¹
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  change (∫⁻ z, ENNReal.ofReal (D (gx-hx) (gy-hy) z) ∂μ) ≤
    ENNReal.ofReal a * (∫⁻ z, ENNReal.ofReal (D gx gy z) ∂μ) +
      ENNReal.ofReal b * (∫⁻ z, ENNReal.ofReal (D hx hy z) ∂μ)
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal a * ENNReal.ofReal (D gx gy z) +
        ENNReal.ofReal b * ENNReal.ofReal (D hx hy z) ∂μ := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (D (gx-hx) (gy-hy) z) ≤
        ENNReal.ofReal a*ENNReal.ofReal (D gx gy z)+ENNReal.ofReal b*ENNReal.ofReal (D hx hy z)
      rw [← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hb,
        ← ENNReal.ofReal_add (mul_nonneg ha (hDNonneg gx gy z)) (mul_nonneg hb (hDNonneg hx hy z))]
      apply ENNReal.ofReal_le_ofReal
      have hf := mul_le_mul_of_nonneg_left (add_le_add
        (norm_sub_square_young (gx (z.re,z.im)) (hx (z.re,z.im)) ε hε)
        (norm_sub_square_young (gy (z.re,z.im)) (hy (z.re,z.im)) ε hε)) (sq_nonneg z.im)
      calc
        _ ≤ _ := hf
        _ = _ := by dsimp only [D,a,b]; ring
    _ = _ := by
      rw [lintegral_add_left' (huM.const_mul _),lintegral_const_mul'' _ huM,lintegral_const_mul'' _ hvM]

/-- A smooth Dirichlet Rayleigh bound passes to the actual zero-extension
form closure on the same open interior. -/
theorem coreDirichlet_energy_lower_of_smooth (M : Set (ActualPDE.Surface Γ))
    (c : ℝ≥0∞) (u : ActualPDE.Surface Γ → ℂ) (hu : HasCoreDirichletForm M u)
    (hSmooth : ∀ f : ActualPDE.Surface Γ → ℂ, ActualPDE.IsSmoothSquareIntegrable Γ f →
      HasCompactSupport f → tsupport f ⊆ interior M → weakEnergy Γ f < ⊤ →
      c * squareMass f univ ≤ weakEnergy Γ f) :
    c * squareMass u univ ≤ weakEnergy Γ u := by
  by_cases hmass : squareMass u univ = 0
  · rw [hmass, mul_zero]
    exact bot_le
  obtain ⟨huL2,huE,F,hF,hM0,hE0⟩ := hu
  let hn (n : ℕ) := (hF n).1.2
  let v := huL2.toLp u
  let V (n : ℕ) := (hn n).toLp (F n)
  have hMForm (n : ℕ) : squareMass (u-F n) univ = ENNReal.ofReal (dist (V n) v ^ 2) := by
    rw [mass_eq_norm_sq (huL2.sub (hn n)),MemLp.toLp_sub,dist_comm,dist_eq_norm]
  have hMreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hM0
  have hV : Tendsto V atTop (𝓝 v) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := (Real.continuous_sqrt.tendsto 0).comp hMreal
    change Tendsto (fun n => Real.sqrt (ENNReal.toReal (squareMass (u-F n) univ))) atTop
      (𝓝 (Real.sqrt (ENNReal.toReal 0))) at h
    simpa only [hMForm,ENNReal.toReal_ofReal (sq_nonneg _),
      Real.sqrt_sq dist_nonneg,ENNReal.toReal_zero,Real.sqrt_zero] using h
  have hM : Tendsto (fun n => squareMass (F n) univ) atTop (𝓝 (squareMass u univ)) := by
    simp only [mass_eq_norm_sq huL2]
    have hMn (n : ℕ) := mass_eq_norm_sq (hn n)
    simp only [hMn]
    exact ENNReal.tendsto_ofReal (hV.norm.pow 2)
  have hB (ε : ℝ) (hε : 0 < ε) :
      c * squareMass u univ ≤ ENNReal.ofReal (1+ε) * weakEnergy Γ u := by
    have hUpper (n : ℕ) : weakEnergy Γ (F n) ≤
        ENNReal.ofReal (1+ε) * weakEnergy Γ u + ENNReal.ofReal (1+ε⁻¹) * weakEnergy Γ (u-F n) := by
      have hE : weakEnergy Γ (u-F n) < ⊤ := by
        have h := weakEnergy_sub_young u (F n) huE (hF n).2.2.2 1 (by norm_num)
        exact h.trans_lt (ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top huE,
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hF n).2.2.2⟩)
      simpa only [sub_sub_cancel] using weakEnergy_sub_young u (u-F n) huE hE ε hε
    have hU := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1+ε⁻¹)) hE0
      (Or.inr ENNReal.ofReal_ne_top)
    have hQ := ENNReal.Tendsto.const_mul (a := c) hM (Or.inl hmass)
    have hU' := (tendsto_const_nhds (x := ENNReal.ofReal (1+ε)*weakEnergy Γ u)).add hU
    have hU'' : Tendsto (fun n => ENNReal.ofReal (1+ε)*weakEnergy Γ u +
        ENNReal.ofReal (1+ε⁻¹)*weakEnergy Γ (u-F n)) atTop
        (𝓝 (ENNReal.ofReal (1+ε)*weakEnergy Γ u)) := by
      simpa only [mul_zero,add_zero] using hU'
    exact le_of_tendsto_of_tendsto' hQ hU'' (fun n => (hSmooth (F n) (hF n).1 (hF n).2.1 (hF n).2.2.1 (hF n).2.2.2).trans (hUpper n))
  have hEps : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  have hε' := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).add hEps)
  have hLim := ENNReal.Tendsto.mul_const hε' (Or.inr huE.ne)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (show Tendsto (fun n : ℕ => ENNReal.ofReal (1+1/(n:ℝ))*weakEnergy Γ u)
      atTop (𝓝 (weakEnergy Γ u)) from by simpa only [add_zero,ENNReal.ofReal_one,one_mul] using hLim)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn'
  exact hB (1/(n:ℝ)) (one_div_pos.mpr (by exact_mod_cast hn'))

/-- The Rayleigh infimum using exactly the compact-interior smooth tests
on the original quotient, with both integrals taken after zero extension. -/
def smoothCoreDirichletBottom (M : Set (ActualPDE.Surface Γ)) : ℝ≥0∞ :=
  ⨅ (f : ActualPDE.Surface Γ → ℂ) (hf : ActualPDE.IsSmoothSquareIntegrable Γ f),
    ⨅ (_ : hf.2.toLp f ≠ 0) (_ : HasCompactSupport f) (_ : tsupport f ⊆ interior M)
      (_ : weakEnergy Γ f < ⊤), weakEnergy Γ f / squareMass f univ

private theorem weakEnergy_zero : weakEnergy Γ (0 : ActualPDE.Surface Γ → ℂ) = 0 := by
  have hp : planeLift Γ (0 : ActualPDE.Surface Γ → ℂ) = 0 := by
    funext p
    by_cases h : 0 < p.2 <;> simp [planeLift, ActualPDE.zeroExtendedLift, h]
  have hG : IsWeakGradient Γ (0 : ActualPDE.Surface Γ → ℂ) 0 0 := by
    simp only [IsWeakGradient, hp]
    exact weakGradientOn_const upperPlane 0
  rw [weakEnergy_eq_gradientEnergy Γ hG]
  simp [gradientEnergy]

/-- An actual smooth test with compact interior support and finite energy
belongs to the zero-extension domain using its constant approximation. -/
theorem hasCoreDirichletForm_of_smooth {M : Set (ActualPDE.Surface Γ)}
    {f : ActualPDE.Surface Γ → ℂ} (hf : ActualPDE.IsSmoothSquareIntegrable Γ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ interior M) (he : weakEnergy Γ f < ⊤) :
    HasCoreDirichletForm M f := by
  refine ⟨hf.2, he, fun _ => f, fun _ => ⟨hf, hc, hs, he⟩, ?_, ?_⟩
  · simp [squareMass]
  · simp [weakEnergy_zero]

/-- The original Dirichlet Rayleigh quotient has the same infimum on the
weak zero-extension form and on smooth tests compactly supported in the
interior. The equality uses the existing form-domain approximation. -/
theorem coreDirichletBottom_eq_smoothCoreBottom (M : Set (ActualPDE.Surface Γ)) :
    coreDirichletBottom M = smoothCoreDirichletBottom M := by
  apply le_antisymm
  · refine le_iInf fun f => le_iInf fun hf => le_iInf fun hn => le_iInf fun hc =>
      le_iInf fun hs => le_iInf fun he => ?_
    have hD := hasCoreDirichletForm_of_smooth hf hc hs he
    exact iInf_le_of_le f (iInf_le_of_le hf.2 (iInf_le_of_le hn (iInf_le_of_le hD le_rfl)))
  · refine le_iInf fun u => le_iInf fun hu => le_iInf fun hn => le_iInf fun hD => ?_
    apply (ENNReal.le_div_iff_mul_le (Or.inl (squareMass_univ_ne_zero_of_toLp hu hn))
      (Or.inl (squareMass_univ_ne_top hu))).2
    apply coreDirichlet_energy_lower_of_smooth M _ u hD
    intro f hf hc hs he
    by_cases hz : hf.2.toLp f = 0
    · rw [squareMass_univ_eq_zero_of_toLp hf.2 hz, mul_zero]
      exact bot_le
    apply (ENNReal.le_div_iff_mul_le (Or.inl (squareMass_univ_ne_zero_of_toLp hf.2 hz))
      (Or.inl (squareMass_univ_ne_top hf.2))).mp
    exact iInf_le_of_le f (iInf_le_of_le hf (iInf_le_of_le hz
      (iInf_le_of_le hc (iInf_le_of_le hs (iInf_le_of_le he le_rfl)))))

private theorem coreDirichlet_mass_le_energy {M : Set (ActualPDE.Surface Γ)}
    {f : ActualPDE.Surface Γ → ℂ} (hf : HasCoreDirichletForm M f) :
    min 1 (coreDirichletBottom M) * squareMass f univ ≤ weakEnergy Γ f := by
  by_cases hz : hf.1.toLp f = 0
  · rw [squareMass_univ_eq_zero_of_toLp hf.1 hz, mul_zero]
    exact bot_le
  apply (ENNReal.le_div_iff_mul_le (Or.inl (squareMass_univ_ne_zero_of_toLp hf.1 hz))
    (Or.inl (squareMass_univ_ne_top hf.1))).mp
  apply (min_le_right _ _).trans
  exact iInf_le_of_le f (iInf_le_of_le hf.1 (iInf_le_of_le hz (iInf_le_of_le hf le_rfl)))

private theorem norm_mul_cutoff_le {x : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x * (t : ℂ)‖ ≤ ‖x‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 (norm_nonneg x)

private theorem cutoff_squareMass_le {f : ActualPDE.Surface Γ → ℂ}
    {χ : ActualPDE.Surface Γ → ℝ} (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
    squareMass (fun x => f x * (χ x : ℂ)) univ ≤ squareMass f univ := by
  unfold squareMass
  apply lintegral_mono
  intro x
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_mul_cutoff_le (hχ x)) _

private theorem smooth_cutoff_mul {χ : ActualPDE.Surface Γ → ℝ} {q : Plane → ℝ}
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) q upperPlane)
    (hproj : ∀ z : ℍ, q (z.re, z.im) = χ (OrbitSurface.projection Γ z))
    {f : ActualPDE.Surface Γ → ℂ} (hf : ActualPDE.IsSmoothSquareIntegrable Γ f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ (fun x => f x * (χ x : ℂ)))
      ActualPDE.upperHalfPlaneSet := by
  have hq' : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ => q (z.re, z.im))
      ActualPDE.upperHalfPlaneSet :=
    hq.comp (Complex.equivRealProdCLM.contDiff.contDiffOn) fun _ hz => hz
  have hqC : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ => (q (z.re, z.im) : ℂ))
      ActualPDE.upperHalfPlaneSet := Complex.ofRealCLM.contDiff.comp_contDiffOn hq'
  apply (hf.1.mul hqC).congr
  intro z hz
  have hpos : 0 < z.im := hz
  rw [show q (z.re, z.im) = χ (OrbitSurface.projection Γ ⟨z, hpos⟩) from hproj ⟨z, hpos⟩]
  simp only [ActualPDE.zeroExtendedLift, dite_eq_left hpos]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem cutoff_mul_support {χ : ActualPDE.Surface Γ → ℝ}
    {f : ActualPDE.Surface Γ → ℂ} (hc : HasCompactSupport χ) :
    HasCompactSupport (fun x => f x * (χ x : ℂ)) ∧
      tsupport (fun x => f x * (χ x : ℂ)) ⊆ tsupport χ := by
  let χC : ActualPDE.Surface Γ → ℂ := fun x => χ x
  exact ⟨(hc.comp_left Complex.ofReal_zero).mul_left,
    tsupport_mul_subset_right.trans (closure_mono (fun x hx hχ =>
      hx (by simpa only [χC, Complex.ofReal_eq_zero] using hχ)))⟩

/-- The actual smooth multiplier preserves convergence in the weak form
norm. A compact-interior cutoff of an original weak function belongs to
the zero-extension Dirichlet form domain. -/
theorem weak_cutoff_mem_coreDirichletForm (T M : Set (ActualPDE.Surface Γ))
    (hT : MeasurableSet T) (χ : ActualPDE.Surface Γ → ℝ) (hχ : Measurable χ)
    (hχbounds : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχone : EqOn χ (fun _ => 1) Tᶜ)
    (hχcompact : HasCompactSupport χ) (hχsupport : tsupport χ ⊆ interior M)
    (q : Plane → ℝ) (hq : ContDiffOn ℝ (⊤ : ℕ∞) q upperPlane)
    (hqproj : ∀ z : ℍ, q (z.re, z.im) = χ (OrbitSurface.projection Γ z))
    (B : ℝ) (hderiv : ∀ z : ℍ,
      (z.im * testX q (z.re, z.im)) ^ 2 + (z.im * testY q (z.re, z.im)) ^ 2 ≤
        (T.indicator fun _ => B ^ 2) (OrbitSurface.projection Γ z))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 area) (hE : weakEnergy Γ f < ⊤) :
    HasCoreDirichletForm M (fun x => f x * (χ x : ℂ)) := by
  let mulCut (u : ActualPDE.Surface Γ → ℂ) x := u x * (χ x : ℂ)
  have hcut (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 area)
      (hU : weakEnergy Γ u < ⊤) :
      MemLp (mulCut u) 2 area ∧ weakEnergy Γ (mulCut u) ≤
        2 * weakEnergy Γ u + ENNReal.ofReal (2 * B ^ 2) * squareMass u T := by
    obtain ⟨gx, gy, hg⟩ := exists_gradient_of_weakEnergy_lt_top hU
    obtain ⟨hmem, _, henergy⟩ := weak_cutoff_mass_energy T hT χ hχ hχbounds hχone q hq
      hqproj B hderiv hu hg
    exact ⟨hmem, henergy⟩
  have hcutFinite {u : ActualPDE.Surface Γ → ℂ} (hu : MemLp u 2 area)
      (hU : weakEnergy Γ u < ⊤) : weakEnergy Γ (mulCut u) < ⊤ := by
    have hmass : squareMass u T < ⊤ := by
      refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr (squareMass_univ_ne_top hu))
      exact lintegral_mono' (Measure.restrict_mono_set _ (subset_univ T)) le_rfl
    exact (hcut u hu hU).2.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hU, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass⟩)
  have hfForm : WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG (hf.toLp f) < ⊤ := by
    rwa [ApprovedClassical.actual_form_dictionary Γ hG f hf]
  obtain ⟨F, hF, _, hFenergy, hFmass, hDiff, _⟩ :=
    WP.V5.Spectral.GeneralCuspNorm.actual_original_finite_energy_compact_approximation Γ hG
      (hf.toLp f) hfForm
  have hFE n : weakEnergy Γ (F n) < ⊤ := by
    rw [← ApprovedClassical.actual_form_dictionary Γ hG (F n) (hF n).2]
    exact hFenergy n
  have hEq n : weakEnergy Γ (f - F n) =
      WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG (hf.toLp f - (hF n).2.toLp (F n)) := by
    rw [← ApprovedClassical.actual_form_dictionary Γ hG _ (hf.sub (hF n).2),
      MemLp.toLp_sub]
  have hE0 : Tendsto (fun n => weakEnergy Γ (f - F n)) atTop (𝓝 0) := by
    simpa only [hEq] using hDiff
  have hM0 : Tendsto (fun n => squareMass (f - F n) univ) atTop (𝓝 0) := by
    have hm n : squareMass (f - F n) univ =
        ENNReal.ofReal (‖hf.toLp f - (hF n).2.toLp (F n)‖ ^ 2) := by
      rw [mass_eq_norm_sq (hf.sub (hF n).2), MemLp.toLp_sub]
    simp only [hm]
    have hsub : Tendsto (fun n => hf.toLp f - (hF n).2.toLp (F n)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := hf.toLp f)).sub hFmass
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hsub.norm.pow 2)
  have hmulSub n : mulCut f - mulCut (F n) = mulCut (f - F n) := by
    funext x
    simp only [mulCut, Pi.sub_apply, sub_mul]
  refine ⟨(hcut f hf hE).1, hcutFinite hf hE, fun n => mulCut (F n), ?_, ?_, ?_⟩
  · intro n
    have hs := cutoff_mul_support (f := F n) hχcompact
    exact ⟨⟨smooth_cutoff_mul hq hqproj (hF n), (hcut (F n) (hF n).2 (hFE n)).1⟩,
      hs.1, hs.2.trans hχsupport, hcutFinite (hF n).2 (hFE n)⟩
  · apply tendsto_const_nhds.squeeze hM0 (fun _ => bot_le)
    intro n
    change squareMass (mulCut f - mulCut (F n)) univ ≤ squareMass (f - F n) univ
    rw [hmulSub n]
    exact cutoff_squareMass_le hχbounds
  · have hbound0 : Tendsto (fun n => 2 * weakEnergy Γ (f - F n) +
        ENNReal.ofReal (2 * B ^ 2) * squareMass (f - F n) univ) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (ENNReal.Tendsto.const_mul (a := 2) hE0 (Or.inr (by norm_num))).add
          (ENNReal.Tendsto.const_mul hM0 (Or.inr ENNReal.ofReal_ne_top))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound0
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hE0.eventually_lt_const ENNReal.zero_lt_top] with n hfin
    rw [hmulSub]
    refine (hcut (f - F n) (hf.sub (hF n).2) hfin).2.trans ?_
    gcongr
    exact lintegral_mono' (Measure.restrict_mono_set _ (subset_univ T)) le_rfl

/-- The zero-tail-mean Rayleigh infimum controls the variational Dirichlet
bottom on the actual circumference-b/2 core, as in the first step of R.2. -/
theorem original_eta_ge_dirichlet_bottom : ∃ B : ℝ, 0 < B ∧ ∀
    {G : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry G n),
    let _ : DiscreteTopology C.lift.group := C.discrete
    let _ : IsCancelSMul C.lift.group ℍ := C.free
    OrbitSurface.area C.lift.group univ ≠ ⊤ → ∀ b : ℝ, 0 < b →
      b * Real.exp 1 < 2 * Real.sinh (1 / 4) →
    PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group) →
    let M := deepParabolicTruncation C.lift.group (circumferenceDepth (b / 2))
    let K := ENNReal.ofReal (b ^ 2 / (4 * Real.pi ^ 2))
    min 1 (coreDirichletBottom M) / (2 + (ENNReal.ofReal (2 * B ^ 2) + 1) * K) ≤ eta C.atlas b := by
  obtain ⟨B, hB, hcut⟩ := exists_original_cusp_cutoff
  refine ⟨B, hB, ?_⟩
  intro G n C
  dsimp only
  let := C.discrete
  let := C.free
  intro hfinite b hb hsmall hG
  let T := parabolicThinPart C.lift.group (circumferenceDepth b)
  let M := deepParabolicTruncation C.lift.group (circumferenceDepth (b / 2))
  let K := ENNReal.ofReal (b ^ 2 / (4 * Real.pi ^ 2))
  let D := 2 + (ENNReal.ofReal (2 * B ^ 2) + 1) * K
  let α := min 1 (coreDirichletBottom M)
  have hα : α ≤ 1 := min_le_left _ _
  have hDpos : D ≠ 0 := by
    dsimp [D]
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) le_self_add)
  have hDfin : D ≠ ⊤ := by
    apply ne_of_lt
    exact ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.mul_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, by simp⟩) ENNReal.ofReal_lt_top⟩
  have hT : MeasurableSet T :=
    (WP.Geometry.HyperbolicCompactCore.isOpen_parabolicThinPart C.lift.group _).measurableSet
  obtain ⟨χ, q, hχ, hχbounds, hχone, hχcompact, hχsupport, hq, hqproj, hderiv⟩ :=
    hcut C.lift.group hfinite b hb hsmall
  change α / D ≤ eta C.atlas b
  unfold eta
  refine le_iInf fun f => le_iInf fun hf => le_iInf fun hn => le_iInf fun he => le_iInf fun hz => ?_
  let v : ActualPDE.Surface C.lift.group → ℂ := fun x => f x * (χ x : ℂ)
  have hv : HasCoreDirichletForm M v := weak_cutoff_mem_coreDirichletForm T M hT χ hχ.measurable
    hχbounds hχone hχcompact hχsupport q hq hqproj B hderiv hG hf he
  obtain ⟨gx, gy, hg⟩ := exists_gradient_of_weakEnergy_lt_top he
  obtain ⟨_, hmv, hev⟩ := weak_cutoff_mass_energy T hT χ hχ.measurable hχbounds hχone q hq
    hqproj B hderiv hf hg
  have ht : squareMass f T ≤ K * weakEnergy C.lift.group f :=
    actual_zero_mean_tail_mass_le C b hb (depth_of_small_circumference hb hsmall) hG hf he hz
  have hmain : α * squareMass f univ ≤ D * weakEnergy C.lift.group f := calc
    _ ≤ α * (squareMass v univ + squareMass f T) := by gcongr
    _ ≤ weakEnergy C.lift.group v + squareMass f T := by
      rw [mul_add]
      apply add_le_add (coreDirichlet_mass_le_energy hv)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hα (show 0 ≤ squareMass f T from bot_le)
    _ ≤ (2 * weakEnergy C.lift.group f + ENNReal.ofReal (2 * B ^ 2) *
        (K * weakEnergy C.lift.group f)) + K * weakEnergy C.lift.group f := by
      exact add_le_add (hev.trans (add_le_add_right (mul_le_mul_of_nonneg_left ht (by positivity)) _)) ht
    _ = _ := by
      dsimp only [D]
      ring
  apply (ENNReal.le_div_iff_mul_le (Or.inl (squareMass_univ_ne_zero_of_toLp hf hn))
    (Or.inl (squareMass_univ_ne_top hf))).2
  calc
    α / D * squareMass f univ = (α * squareMass f univ) / D := by
      simp only [div_eq_mul_inv, mul_right_comm]
    _ ≤ (D * weakEnergy C.lift.group f) / D := ENNReal.div_le_div_right hmain D
    _ = _ := by rw [mul_comm, ENNReal.mul_div_cancel_right hDpos hDfin]

/-- The cutoff comparison of Appendix R on the original compact core,
with one absolute coefficient for all the admitted circumferences. The
bottom is computed by smooth tests in the core interior. -/
theorem original_eta_ge_smooth_dirichlet_bottom : ∃ c : ℝ, 0 < c ∧ ∀
    {G : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry G n),
    let _ : DiscreteTopology C.lift.group := C.discrete
    let _ : IsCancelSMul C.lift.group ℍ := C.free
    OrbitSurface.area C.lift.group univ ≠ ⊤ → ∀ b : ℝ, 0 < b →
      b * Real.exp 1 < 2 * Real.sinh (1 / 4) →
    PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group) →
    let M := deepParabolicTruncation C.lift.group (circumferenceDepth (b / 2))
    ENNReal.ofReal c * min 1 (smoothCoreDirichletBottom M) ≤ eta C.atlas b := by
  obtain ⟨B, _, hcut⟩ := original_eta_ge_dirichlet_bottom
  let bmax : ℝ := 2 * Real.sinh (1 / 4) / Real.exp 1
  let Kmax := ENNReal.ofReal (bmax ^ 2 / (4 * Real.pi ^ 2))
  let Dmax : ℝ≥0∞ := 2 + (ENNReal.ofReal (2 * B ^ 2) + 1) * Kmax
  have hDpos : 0 < Dmax := (by norm_num : (0 : ℝ≥0∞) < 2).trans_le le_self_add
  have hDfin : Dmax ≠ ⊤ := by
    apply ne_of_lt
    exact ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.mul_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, by simp⟩) ENNReal.ofReal_lt_top⟩
  have hDR : 0 < Dmax.toReal := ENNReal.toReal_pos hDpos.ne' hDfin
  refine ⟨Dmax.toReal⁻¹, inv_pos.mpr hDR, ?_⟩
  intro G n C
  dsimp only
  let := C.discrete
  let := C.free
  intro hfinite b hb hsmall hG
  let M := deepParabolicTruncation C.lift.group (circumferenceDepth (b / 2))
  let K := ENNReal.ofReal (b ^ 2 / (4 * Real.pi ^ 2))
  have hbmax : b ≤ bmax := (le_div_iff₀ (Real.exp_pos 1)).mpr hsmall.le
  have hK : K ≤ Kmax := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hb.le hbmax _) (by positivity))
  have hD : 2 + (ENNReal.ofReal (2 * B ^ 2) + 1) * K ≤ Dmax :=
    add_le_add le_rfl (mul_le_mul' le_rfl hK)
  change ENNReal.ofReal Dmax.toReal⁻¹ * min 1 (smoothCoreDirichletBottom M) ≤ eta C.atlas b
  calc
    _ = min 1 (coreDirichletBottom M) / Dmax := by
      rw [coreDirichletBottom_eq_smoothCoreBottom, ENNReal.ofReal_inv_of_pos hDR,
        ENNReal.ofReal_toReal hDfin]
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
    _ ≤ min 1 (coreDirichletBottom M) / (2 + (ENNReal.ofReal (2 * B ^ 2) + 1) * K) :=
      ENNReal.div_le_div_left hD _
    _ ≤ eta C.atlas b := hcut C hfinite b hb hsmall hG

end WP.V5.Stage1.DenseCuspZero
