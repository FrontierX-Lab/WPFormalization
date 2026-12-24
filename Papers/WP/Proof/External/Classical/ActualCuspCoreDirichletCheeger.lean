import Papers.WP.Proof.External.Classical.ActualCuspCoreDirichletReal
import Papers.WP.Proof.External.Classical.CuspCoreDirichletCheeger

/-! Dirichlet Cheeger comparison on the genuine compact horocycle core.
The two real components of a test use the same complex weak gradient. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.DenseCuspZero

open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.Spectral.RelativeGeodesic
open scoped ENNReal UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "Q" => OrbitSurface Γ
local notation "ν" => OrbitSurface.area Γ

private theorem core_weak_components (f : Q → ℂ) :
    weakEnergy Γ (fun x => ((f x).re : ℂ)) + weakEnergy Γ (fun x => ((f x).im : ℂ)) ≤
      weakEnergy Γ f := by
  refine le_iInf fun gx => le_iInf fun gy => le_iInf fun hw => ?_
  let R := fun z : ℂ => (z.re : ℂ)
  let I := fun z : ℂ => (z.im : ℂ)
  have hR : planeLift Γ (R ∘ f) = R ∘ planeLift Γ f := by
    funext p
    by_cases hp : 0 < p.2 <;> simp [planeLift, ActualPDE.zeroExtendedLift, hp, R]
  have hI : planeLift Γ (I ∘ f) = I ∘ planeLift Γ f := by
    funext p
    by_cases hp : 0 < p.2 <;> simp [planeLift, ActualPDE.zeroExtendedLift, hp, I]
  have hO : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hwR : IsWeakGradient Γ (R ∘ f) (R ∘ gx) (R ∘ gy) := by
    unfold IsWeakGradient
    rw [hR]
    exact WP.V5.Spectral.WeakLinear.weak_real_part hO hw
  have hwI : IsWeakGradient Γ (I ∘ f) (I ∘ gx) (I ∘ gy) := by
    unfold IsWeakGradient
    rw [hI]
    exact WP.V5.Spectral.WeakLinear.weak_imag_part hO hw
  change weakEnergy Γ (R ∘ f) + weakEnergy Γ (I ∘ f) ≤ _
  rw [weakEnergy_eq_gradientEnergy Γ hwR, weakEnergy_eq_gradientEnergy Γ hwI]
  unfold gradientEnergy
  refine (le_lintegral_add _ _).trans (lintegral_mono fun z => ?_)
  simp only [Function.comp_apply, R, I, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  ring

private theorem core_squareMass_parts (f : Q → ℂ) (hm : MemLp f 2 ν) :
    squareMass f univ = (∫⁻ x, ENNReal.ofReal ((f x).re ^ 2) ∂ν) +
      ∫⁻ x, ENNReal.ofReal ((f x).im ^ 2) ∂ν := by
  rw [squareMass, Measure.restrict_univ]
  have hR : AEMeasurable (fun x => ENNReal.ofReal ((f x).re ^ 2)) ν :=
    ((Complex.continuous_re.measurable.comp_aemeasurable
      hm.aemeasurable).pow_const 2).ennreal_ofReal
  rw [← lintegral_add_left' hR]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]

/-- Complex smooth Dirichlet tests, with no restriction to real-valued functions. -/
theorem core_dirichlet_complex (hf : ν univ ≠ ⊤) (M : Set Q) (f : Q → ℂ)
    (h : ActualPDE.IsSmoothSquareIntegrable Γ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ interior M) :
    originalCoreDirichletCheeger Γ M ^ 2 / 4 * squareMass f univ ≤ weakEnergy Γ f := by
  have hpart (L : ℂ →L[ℝ] ℝ) :
      originalCoreDirichletCheeger Γ M ^ 2 / 4 * (∫⁻ x, ENNReal.ofReal (L (f x) ^ 2) ∂ν) ≤
        weakEnergy Γ (fun x => (L (f x) : ℂ)) := by
    apply core_dirichlet_real Γ hf M (L ∘ f) (hc.comp_left (map_zero L))
      ((tsupport_comp_subset (map_zero L) f).trans hs)
    have hLift : ActualPDE.zeroExtendedLift Γ (fun x => ((L ∘ f) x : ℂ)) =
        Complex.ofRealCLM ∘ L ∘ ActualPDE.zeroExtendedLift Γ f := by
      funext z
      by_cases hz : 0 < z.im <;> simp [ActualPDE.zeroExtendedLift, hz]
    rw [hLift]
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (L.contDiff.comp_contDiffOn h.1)
  rw [core_squareMass_parts Γ f h.2, mul_add]
  exact (add_le_add (hpart Complex.reCLM) (hpart Complex.imCLM)).trans
    (core_weak_components Γ f)

/-- The compact-interior Rayleigh inequality on the actual form closure. -/
theorem core_dirichlet_cheeger_le_bottom (hf : ν univ ≠ ⊤) (M : Set Q) :
    originalCoreDirichletCheeger Γ M ^ 2 / 4 ≤ coreDirichletBottom M := by
  rw [coreDirichletBottom_eq_smoothCoreBottom]
  refine le_iInf fun f => le_iInf fun h => le_iInf fun hn => le_iInf fun hc =>
    le_iInf fun hs => le_iInf fun _ => ?_
  have hm : squareMass f univ = ENNReal.ofReal (‖h.2.toLp f‖ ^ 2) := by
    rw [squareMass, Measure.restrict_univ]
    exact l2_square_mass_eq ν h.2
  have hpos : squareMass f univ ≠ 0 := by
    rw [hm]
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))).ne'
  have hfin : squareMass f univ ≠ ⊤ := hm ▸ ENNReal.ofReal_ne_top
  exact (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hfin)).mpr
    (core_dirichlet_complex Γ hf M f h hc hs)

/-- The required spectral inequality for the original projected Dirichlet operator. -/
theorem compactCoreDirichletCheeger_actual : CompactCoreDirichletCheegerInput := by
  apply compactCoreDirichletCheegerInput_iff_original.mpr
  intro Δ _ _ hf δ hδ hsmall hG
  let M := deepParabolicTruncation Δ δ
  let : Nontrivial (CoreL2 M) := original_coreL2_nontrivial hf δ hδ hsmall
  exact (core_dirichlet_cheeger_le_bottom Δ hf M).trans_eq
    (originalCoreDirichletLaplacian_bottom M hG)

end WP.V5.Stage1.DenseCuspZero
