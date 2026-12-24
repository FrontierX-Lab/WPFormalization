import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalN1CutoffMean
import Mathlib.Probability.Moments.Variance

/-! The two estimates used in N.3, Step 5, derived from infinitesimal heat-flow
identities. The variance path is the second moment of the backwards heat flow.
For the quadratic form we use convexity of squared norms on each time grid,
so that no generator-domain assumption is made on the initial data. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped Topology ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.PlanarCutoffs

/-- Integrate the local carré du champ and Bochner formulas at curvature -1.
Only derivatives strictly between the endpoints are used. -/
theorem heat_variance_of_bochner (F D : ℝ → ℝ)
    (hF : ContinuousOn F (Icc 0 1)) (hD : ContinuousOn D (Icc 0 1))
    (hF' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (2 * D t) t)
    (hD' : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ H : ℝ, 0 ≤ H ∧ HasDerivAt D (2 * (H - D t)) t) :
    IntervalIntegrable D volume 0 1 ∧
    F 1 - F 0 = 2 * ∫ t in (0 : ℝ)..1, D t ∧
    ∀ t ∈ Icc (0 : ℝ) 1, D 0 ≤ Real.exp (2 * t) * D t := by
  have hi : IntervalIntegrable D volume 0 1 := hD.intervalIntegrable_of_Icc zero_le_one
  refine ⟨hi, ?_, ?_⟩
  · have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      zero_le_one hF hF' (hi.const_mul 2)
    rw [intervalIntegral.integral_const_mul] at hf
    exact hf.symm
  let E (t : ℝ) := Real.exp (2 * t) * D t
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∃ r : ℝ, 0 ≤ r ∧ HasDerivAt E r t := by
    obtain ⟨H, hH, h⟩ := hD' t ht
    have he : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * t) * 2) t := by
      simpa using (((hasDerivAt_id t).const_mul 2).exp)
    refine ⟨_, ?_, he.mul h⟩
    convert mul_nonneg (show 0 ≤ Real.exp (2 * t) * 2 by positivity) hH using 1
    ring
  have hmono : MonotoneOn E (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (2 * t))).continuousOn.mul hD
    · rw [interior_Icc]
      intro t ht
      obtain ⟨r, _, hr⟩ := hd t ht
      exact hr.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨r, hr, he⟩ := hd t ht
      exact he.deriv.symm ▸ hr
  intro t ht
  simpa [E] using hmono (left_mem_Icc.mpr zero_le_one) ht ht.1

section Grid

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

def heatSquaredMass (g : X → ℝ) : ℝ := ∫ x, g x * g x ∂μ

/-- Self-adjoint semigroup evolution makes the squared L² mass midpoint convex. -/
theorem heat_squared_midpoint (a b c : X → ℝ)
    (ha : Integrable (fun x => a x * a x) μ)
    (hc : Integrable (fun x => c x * c x) μ)
    (hac : Integrable (fun x => a x * c x) μ)
    (he : (∫ x, a x * c x ∂μ) = heatSquaredMass μ b) :
    heatSquaredMass μ b - heatSquaredMass μ c ≤
      heatSquaredMass μ a - heatSquaredMass μ b := by
  have h := integral_mono (hac.const_mul 2) (ha.add hc)
    (show (fun x => 2 * (a x * c x)) ≤ (fun x => a x * a x + c x * c x)
      from fun x => by dsimp; nlinarith [sq_nonneg (a x - c x)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add ha hc, he] at h
  change 2 * heatSquaredMass μ b ≤ heatSquaredMass μ a + heatSquaredMass μ c at h
  linarith only [h]

def heatGridLoss (g : ℕ → X → ℝ) (n k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((n : ℝ) + 1) / 2 *
    (heatSquaredMass μ (g k) - heatSquaredMass μ (g (k + 1))))

/-- Both limits are allowed to take the value infinity. -/
theorem heat_grid_form_contraction (g : ℕ → ℕ → X → ℝ)
    (hI : ∀ n j k, Integrable (fun x => g n j x * g n k x) μ)
    (hP : ∀ n k, (∫ x, g n k x * g n (k + 2) x ∂μ) = heatSquaredMass μ (g n (k + 1)))
    {E₀ E₁ : ℝ≥0∞}
    (h₀ : Tendsto (fun n => heatGridLoss μ (g n) n 0) atTop (𝓝 E₀))
    (h₁ : Tendsto (fun n => heatGridLoss μ (g n) n (n + 1)) atTop (𝓝 E₁)) :
    E₁ ≤ E₀ := by
  apply le_of_tendsto_of_tendsto h₁ h₀
  refine Eventually.of_forall fun n => ?_
  have hstep (k : ℕ) : heatGridLoss μ (g n) n (k + 1) ≤ heatGridLoss μ (g n) n k := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (heat_squared_midpoint μ _ _ _
      (hI n k k) (hI n (k + 2) (k + 2)) (hI n k (k + 2)) (hP n k)) (by positivity)
  exact antitone_nat_of_succ_le hstep (Nat.zero_le (n + 1))

end Grid

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Symmetry of the actual quotient transition. The periodized kernel is
on the same fundamental domain as the original area measure. -/
theorem heat_quotient_pairing (κ : ℍ → Measure ℍ)
    (hProb : ∀ p, IsProbabilityMeasure (κ p))
    (hIso : ∀ (A : SL(2, ℝ)) (p : ℍ), κ (A • p) = Measure.map (fun z => A • z) (κ p))
    (k : ℍ → ℍ → ℝ≥0∞) (hk : Measurable (Function.uncurry k))
    (hDensity : ∀ p, κ p = volume.withDensity (k p))
    (hSym : ∀ p q, k p q = k q p) (hDeck : ∀ (g : Γ) p q, k (g • p) (g • q) = k p q)
    (a b : OrbitSurface Γ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (ha' : ∀ q, a q ∈ Icc (0 : ℝ) 1) (hb' : ∀ q, b q ∈ Icc (0 : ℝ) 1)
    (hu : Measurable (oldQuotientHeatOutput Γ κ a))
    (hv : Measurable (oldQuotientHeatOutput Γ κ b)) :
    (∫ x, a x * oldQuotientHeatOutput Γ κ b x ∂OrbitSurface.area Γ) =
      ∫ x, b x * oldQuotientHeatOutput Γ κ a x ∂OrbitSurface.area Γ := by
  let π := OrbitSurface.projection Γ
  let μ := (volume : Measure ℍ).restrict (OrbitSurface.fundamentalDomain Γ)
  let J (p q : ℍ) := ∑' γ : Γ, k p (γ • q)
  have hπ : Measurable π := OrbitSurface.measurable_projection Γ
  have hμ : OrbitSurface.area Γ = Measure.map π μ := rfl
  have hk' (p : ℍ) : Measurable (k p) := hk.comp (measurable_const.prodMk measurable_id)
  have hJ : Measurable (Function.uncurry J) := Measurable.tsum fun γ =>
    hk.comp (measurable_fst.prodMk ((measurable_const_smul γ).comp measurable_snd))
  have hSym' (p q : ℍ) : J p q = J q p := by
    change (∑' γ : Γ, k p (γ • q)) = ∑' γ : Γ, k q (γ • p)
    calc
      _ = ∑' γ : Γ, k q (γ⁻¹ • p) := by
        congr 1
        funext γ
        rw [hSym p (γ • q),←hDeck γ q (γ⁻¹ • p),smul_inv_smul]
      _ = _ := (Equiv.inv Γ).tsum_eq (fun γ : Γ => k q (γ • p))
  have hRead (f : OrbitSurface Γ → ℝ) (hf : Measurable f) (hF : ∀ q, f q ∈ Icc (0 : ℝ) 1)
      (p : ℍ) : ENNReal.ofReal (oldQuotientHeatOutput Γ κ f (π p)) =
      ∫⁻ q, J p q * ENNReal.ofReal (f (π q)) ∂μ := by
    let g := fun p => ENNReal.ofReal (f (π p))
    have hG : Measurable g := (hf.comp hπ).ennreal_ofReal
    have hProb' : IsProbabilityMeasure (oldQuotientHeatKernel Γ κ (π p)) := by
      rw [old_quotient_heat_kernel_projection Γ κ hIso p]
      exact (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr (hProb p)
    rw [old_quotient_heat_output_eq Γ κ f hF (π p) hProb',
      old_quotient_heat_kernel_projection Γ κ hIso p,
      lintegral_map hf.ennreal_ofReal hπ, hDensity p,
      lintegral_withDensity_eq_lintegral_mul _ (hk' p) hG]
    have h := (OrbitSurface.isFundamentalDomain Γ).lintegral_eq_tsum'' (fun q => k p q * g q)
    have hTerm (γ : Γ) : AEMeasurable (fun q : ℍ => k p (γ • q) * g (γ • q)) μ :=
      (((hk' p).mul hG).comp (measurable_const_smul γ)).aemeasurable
    have hSum := lintegral_tsum hTerm
    change (∫⁻ q, k p q * g q) = (∑' γ : Γ, ∫⁻ q, k p (γ • q) * g (γ • q) ∂μ) at h
    rw [←hSum] at h
    refine h.trans (lintegral_congr fun q => ?_)
    simp only [g,π,OrbitSurface.projection_smul,ENNReal.tsum_mul_right,J]
  let A (p : ℍ) := ENNReal.ofReal (a (π p))
  let B (p : ℍ) := ENNReal.ofReal (b (π p))
  have hA : Measurable A := (ha.comp hπ).ennreal_ofReal
  have hB : Measurable B := (hb.comp hπ).ennreal_ofReal
  have h₁ : ∀ᵐ x ∂OrbitSurface.area Γ, 0 ≤ a x * oldQuotientHeatOutput Γ κ b x :=
    Eventually.of_forall fun x => mul_nonneg (ha' x).1 ENNReal.toReal_nonneg
  have h₂ : ∀ᵐ x ∂OrbitSurface.area Γ, 0 ≤ b x * oldQuotientHeatOutput Γ κ a x :=
    Eventually.of_forall fun x => mul_nonneg (hb' x).1 ENNReal.toReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae h₁ (ha.mul hv).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae h₂ (hb.mul hu).aestronglyMeasurable]
  congr 1
  have ma : Measurable (fun x => a x * oldQuotientHeatOutput Γ κ b x) := ha.mul hv
  have mb : Measurable (fun x => b x * oldQuotientHeatOutput Γ κ a x) := hb.mul hu
  rw [hμ, lintegral_map ma.ennreal_ofReal hπ, lintegral_map mb.ennreal_ofReal hπ]
  simp_rw [ENNReal.ofReal_mul (ha' _).1, ENNReal.ofReal_mul (hb' _).1,
    hRead a ha ha', hRead b hb hb', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change (∫⁻ p, ∫⁻ q, A p * (J p q * B q) ∂μ ∂μ) =
    ∫⁻ q, ∫⁻ p, B q * (J q p * A p) ∂μ ∂μ
  have hm : Measurable (Function.uncurry fun p q => A p * (J p q * B q)) :=
    (hA.comp measurable_fst).mul (hJ.mul (hB.comp measurable_snd))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun q => lintegral_congr fun p => ?_
  rw [hSym' p q]
  ac_rfl


/-- The short-time squared-norm difference quotient on the original surface.
Time increments tend to zero through the reciprocals of positive integers. -/
def heatNormSlope {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : ℝ → X → ℝ)
    (t : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((n : ℝ) + 1) / 2 *
    (heatSquaredMass μ (g t) - heatSquaredMass μ (g (t + 1 / ((n : ℝ) + 1)))))

/-- Symmetric transition kernels and the short-time form identity imply
contraction, without assuming any global inequality between the energies. -/
theorem heat_quotient_form_contraction
    (κ : ℝ → ℍ → Measure ℍ) (k : ℝ → ℍ → ℍ → ℝ≥0∞)
    (hKernel : ∀ t : ℝ, 0 < t →
      (∀ p, IsProbabilityMeasure (κ t p)) ∧
      (∀ (A : SL(2, ℝ)) (p : ℍ), κ t (A • p) = Measure.map (fun z => A • z) (κ t p)) ∧
      Measurable (Function.uncurry (k t)) ∧ (∀ p, κ t p = volume.withDensity (k t p)) ∧
      (∀ p q, k t p q = k t q p) ∧ (∀ (A : SL(2, ℝ)) p q, k t (A • p) (A • q) = k t p q))
    (g : ℝ → OrbitSurface Γ → ℝ)
    (hm : ∀ t : ℝ, 0 ≤ t → Measurable (g t))
    (hr : ∀ t : ℝ, 0 ≤ t → ∀ x, g t x ∈ Icc (0 : ℝ) 1)
    (hl : ∀ t : ℝ, 0 ≤ t → MemLp (g t) 2 (OrbitSurface.area Γ))
    (hp : ∀ s t : ℝ, 0 ≤ s → 0 < t → oldQuotientHeatOutput Γ (κ t) (g s) = g (s + t))
    (hform : ∀ s ∈ ({0, 1} : Set ℝ), Tendsto (heatNormSlope (OrbitSurface.area Γ) g s) atTop
      (𝓝 (weakEnergy Γ (fun x => (g s x : ℂ))))) :
    weakEnergy Γ (fun x => (g 1 x : ℂ)) ≤ weakEnergy Γ (fun x => (g 0 x : ℂ)) := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let T (n j : ℕ) : ℝ := (j : ℝ) * δ n
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hT (n j : ℕ) : 0 ≤ T n j := mul_nonneg (Nat.cast_nonneg _) (hδ _).le
  have hstep (n j : ℕ) : T n (j + 1) = T n j + δ n := by simp [T, add_mul]
  have hOne (n : ℕ) : T n (n + 1) = 1 := by
    simp only [T, δ, Nat.cast_add, Nat.cast_one]
    field_simp
  let G (n j : ℕ) := g (T n j)
  have he (n j : ℕ) : oldQuotientHeatOutput Γ (κ (δ n)) (G n j) = G n (j + 1) := by
    unfold G
    rw [hp _ _ (hT _ _) (hδ _), hstep]
  apply heat_grid_form_contraction (OrbitSurface.area Γ) G
  · intro n i j
    exact (hl _ (hT n i)).integrable_mul (hl _ (hT n j))
  · intro n j
    obtain ⟨hP, hI, hM, hD, hS, hA⟩ := hKernel _ (hδ n)
    have hmeas (i : ℕ) : Measurable (oldQuotientHeatOutput Γ (κ (δ n)) (G n i)) :=
      (he n i).symm ▸ hm _ (hT n (i + 1))
    have h := heat_quotient_pairing Γ _ hP hI _ hM hD hS (fun γ => hA γ)
      (G n j) (G n (j + 1)) (hm _ (hT _ _)) (hm _ (hT _ _))
      (hr _ (hT _ _)) (hr _ (hT _ _)) (hmeas j) (hmeas (j + 1))
    rw [he n j, he n (j + 1)] at h
    exact h
  · convert hform 0 (by simp) using 1
    funext n
    simp only [heatGridLoss, G, heatNormSlope, hstep, show T n 0 = 0 by simp [T], δ]
  · convert hform 1 (by simp) using 1
    funext n
    simp only [heatGridLoss, G, heatNormSlope, hstep n (n + 1), hOne, δ]


omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem heat_quotient_jensen (κ : ℍ → Measure ℍ)
    (f : OrbitSurface Γ → ℝ) (hf : Measurable f) (hr : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (x : OrbitSurface Γ) (hp : IsProbabilityMeasure (oldQuotientHeatKernel Γ κ x)) :
    oldQuotientHeatOutput Γ κ f x ^ 2 ≤ oldQuotientHeatOutput Γ κ (fun y => f y ^ 2) x := by
  let μ := oldQuotientHeatKernel Γ κ x
  let : IsProbabilityMeasure μ := hp
  have hl : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hr y).1]; exact (hr y).2)
  have hn := ProbabilityTheory.variance_nonneg f μ
  rw [ProbabilityTheory.variance_eq_sub hl, sub_nonneg] at hn
  change (∫ y, f y ∂μ) ^ 2 ≤ ∫ y, f y ^ 2 ∂μ at hn
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => (hr y).1)
      hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => sq_nonneg (f y))
      (hf.pow_const 2).aestronglyMeasurable] at hn
  exact hn

/-- The projected Markov operator takes bounded nonnegative L² inputs into L²
even on quotients of infinite area. -/
theorem heat_quotient_l2 (κ : ℍ → Measure ℍ)
    (hProb : ∀ p, IsProbabilityMeasure (κ p))
    (hIso : ∀ (A : SL(2, ℝ)) (p : ℍ), κ (A • p) = Measure.map (fun z => A • z) (κ p))
    (k : ℍ → ℍ → ℝ≥0∞) (hk : Measurable (Function.uncurry k))
    (hDensity : ∀ p, κ p = volume.withDensity (k p))
    (hSym : ∀ p q, k p q = k q p) (hDeck : ∀ (g : Γ) p q, k (g • p) (g • q) = k p q)
    (f : OrbitSurface Γ → ℝ) (hf : Measurable f) (hr : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hl : MemLp f 2 (OrbitSurface.area Γ))
    (hu : Measurable (oldQuotientHeatOutput Γ κ f))
    (hv : Measurable (oldQuotientHeatOutput Γ κ (fun x => f x ^ 2))) :
    MemLp (oldQuotientHeatOutput Γ κ f) 2 (OrbitSurface.area Γ) := by
  have hp (x : OrbitSurface Γ) : IsProbabilityMeasure (oldQuotientHeatKernel Γ κ x) := by
    obtain ⟨p, rfl⟩ := OrbitSurface.projection_surjective Γ x
    rw [old_quotient_heat_kernel_projection Γ κ hIso p]
    exact (Measure.isProbabilityMeasure_map_iff
      (OrbitSurface.measurable_projection Γ).aemeasurable).mpr (hProb p)
  have hr' (x : OrbitSurface Γ) : f x ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by nlinarith [(hr x).1, (hr x).2]⟩
  have h := old_quotient_heat_output_preserves_mass Γ κ hProb hIso k hk hDensity hSym hDeck
    (fun x => f x ^ 2) (hf.pow_const 2) hr' hv
  apply (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr
  refine ⟨(hu.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
  refine lt_of_le_of_lt (lintegral_mono fun x =>
    ENNReal.ofReal_le_ofReal (heat_quotient_jensen Γ κ f hf hr x (hp x))) ?_
  rw [h]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mp
    hl.integrable_sq.2


omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem heat_projected_integral (κ : ℍ → Measure ℍ)
    (hIso : ∀ (A : SL(2, ℝ)) (p : ℍ), κ (A • p) = Measure.map (fun z => A • z) (κ p))
    (f : OrbitSurface Γ → ℝ) (hf : Measurable f) (z : ℍ) :
    oldQuotientHeatOutput Γ κ f (OrbitSurface.projection Γ z) =
      (∫⁻ w, ENNReal.ofReal (f (OrbitSurface.projection Γ w)) ∂κ z).toReal := by
  rw [oldQuotientHeatOutput, old_quotient_heat_kernel_projection Γ κ hIso z,
    lintegral_map hf.ennreal_ofReal (OrbitSurface.measurable_projection Γ)]

theorem heat_quotient_measurable (κ : ℍ → Measure ℍ)
    (hIso : ∀ (A : SL(2, ℝ)) (p : ℍ), κ (A • p) = Measure.map (fun z => A • z) (κ p))
    (k : ℍ → ℍ → ℝ≥0∞) (hk : Measurable (Function.uncurry k))
    (hDensity : ∀ p, κ p = volume.withDensity (k p))
    (f : OrbitSurface Γ → ℝ) (hf : Measurable f) :
    Measurable (oldQuotientHeatOutput Γ κ f) := by
  let π := OrbitSurface.projection Γ
  let u := oldQuotientHeatOutput Γ κ f
  let g (p : ℍ) := ENNReal.ofReal (f (π p))
  have hg : Measurable g := (hf.comp (OrbitSurface.measurable_projection Γ)).ennreal_ofReal
  have hm : Measurable (u ∘ π) := by
    have he : u ∘ π = fun z => (∫⁻ w, k z w * g w).toReal := by
      funext z
      dsimp only [u, π, Function.comp_apply]
      rw [heat_projected_integral Γ κ hIso f hf,
        hDensity, lintegral_withDensity_eq_lintegral_mul _ (show Measurable (k z) from
          hk.comp (measurable_const.prodMk measurable_id)) hg]
      rfl
    rw [he]
    exact (Measurable.lintegral_prod_right
      (show Measurable (Function.uncurry fun z w => k z w * g w) from
        hk.mul (hg.comp measurable_snd))).ennreal_toReal
  intro s hs
  have he : u ⁻¹' s = π '' ((u ∘ π) ⁻¹' s ∩ OrbitSurface.fundamentalDomain Γ) := by
    rw [preimage_comp, image_preimage_inter, OrbitSurface.image_fundamentalDomain, inter_univ]
  rw [he]
  exact ((hm hs).inter (OrbitSurface.measurable_fundamentalDomain Γ)).image_of_continuousOn_injOn
    (OrbitSurface.continuous_projection Γ).continuousOn
    ((OrbitSurface.injOn_fundamentalDomain Γ).mono inter_subset_right)


/-- Only properties of the transition on the universal cover. No choice of
surface, input function or gradient is involved in these conditions. -/
def SymmetricPlaneTransition (κ : ℍ → Measure ℍ) (k : ℍ → ℍ → ℝ≥0∞) : Prop :=
  (∀ p, IsProbabilityMeasure (κ p)) ∧
  (∀ (A : SL(2, ℝ)) (p : ℍ), κ (A • p) = Measure.map (fun z => A • z) (κ p)) ∧
  Measurable (Function.uncurry k) ∧ (∀ p, κ p = volume.withDensity (k p)) ∧
  (∀ p q, k p q = k q p) ∧ (∀ (A : SL(2, ℝ)) p q, k (A • p) (A • q) = k p q)

def heatTrajectory (κ : ℝ → ℍ → Measure ℍ) (f : OrbitSurface Γ → ℝ)
    (t : ℝ) : OrbitSurface Γ → ℝ :=
  if t = 0 then f else oldQuotientHeatOutput Γ (κ t) f

def PlaneSemigroupLaw (κ : ℝ → ℍ → Measure ℍ) : Prop :=
  ∀ s t : ℝ, 0 < s → 0 < t → ∀ z : ℍ, ∀ u : ℍ → ℝ≥0∞, Measurable u →
    (∫⁻ w, ∫⁻ v, u v ∂κ s w ∂κ t z) = ∫⁻ v, u v ∂κ (s + t) z

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem heat_projected_probability {κ : ℍ → Measure ℍ} {k : ℍ → ℍ → ℝ≥0∞}
    (h : SymmetricPlaneTransition κ k) (x : OrbitSurface Γ) :
    IsProbabilityMeasure (oldQuotientHeatKernel Γ κ x) := by
  obtain ⟨p, rfl⟩ := OrbitSurface.projection_surjective Γ x
  rw [old_quotient_heat_kernel_projection Γ κ h.2.1 p]
  exact (Measure.isProbabilityMeasure_map_iff
    (OrbitSurface.measurable_projection Γ).aemeasurable).mpr (h.1 p)

/-- The convolution law on the cover descends to each original quotient. -/
theorem heat_quotient_semigroup {κ : ℝ → ℍ → Measure ℍ} {k : ℝ → ℍ → ℍ → ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → SymmetricPlaneTransition (κ t) (k t)) (hp : PlaneSemigroupLaw κ)
    (f : OrbitSurface Γ → ℝ) (hf : Measurable f) (hr : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 < t) :
    oldQuotientHeatOutput Γ (κ t) (heatTrajectory Γ κ f s) = heatTrajectory Γ κ f (s + t) := by
  rcases hs.eq_or_lt with he | hs
  · subst s
    simp [heatTrajectory, ht.ne']
  have hst := add_pos hs ht
  simp only [heatTrajectory, ite_eq_right hs.ne', ite_eq_right hst.ne']
  have hm := heat_quotient_measurable Γ _ (h s hs).2.1 _ (h s hs).2.2.1
    (h s hs).2.2.2.1 f hf
  funext x
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ x
  rw [heat_projected_integral Γ _ (h t ht).2.1 _ hm,
    heat_projected_integral Γ _ (h (s + t) hst).2.1 _ hf,
    ← hp s t hs ht z (fun w => ENNReal.ofReal (f (OrbitSurface.projection Γ w)))
      (hf.comp (OrbitSurface.measurable_projection Γ)).ennreal_ofReal]
  congr 1
  apply lintegral_congr
  intro w
  rw [old_quotient_heat_output_eq Γ (κ s) f hr _
      (heat_projected_probability Γ (h s hs) (OrbitSurface.projection Γ w)),
    old_quotient_heat_kernel_projection Γ (κ s) (h s hs).2.1 w,
    lintegral_map hf.ennreal_ofReal (OrbitSurface.measurable_projection Γ)]


/-- The actual projected flow on the original surface. The only analytic
input for the form estimate beyond the plane laws is the infinitesimal
identification of the squared-norm derivative with the given weak form. -/
theorem heat_trajectory_contraction {κ : ℝ → ℍ → Measure ℍ} {k : ℝ → ℍ → ℍ → ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → SymmetricPlaneTransition (κ t) (k t)) (hp : PlaneSemigroupLaw κ)
    (f : OrbitSurface Γ → ℝ) (hf : Measurable f) (hr : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hl : MemLp (fun q => (f q : ℂ)) 2 (OrbitSurface.area Γ))
    (hform : ∀ s ∈ ({0, 1} : Set ℝ),
      Tendsto (heatNormSlope (OrbitSurface.area Γ) (heatTrajectory Γ κ f) s) atTop
        (𝓝 (weakEnergy Γ (fun x => (heatTrajectory Γ κ f s x : ℂ))))) :
    weakEnergy Γ (fun x => (oldQuotientHeatOutput Γ (κ 1) f x : ℂ)) ≤
      weakEnergy Γ (fun x => (f x : ℂ)) := by
  have hL : MemLp f 2 (OrbitSurface.area Γ) :=
    hl.mono hf.aestronglyMeasurable (Eventually.of_forall fun x => by simp)
  have hm (t : ℝ) (ht : 0 ≤ t) : Measurable (heatTrajectory Γ κ f t) := by
    rcases ht.eq_or_lt with ht | ht
    · simpa [heatTrajectory, ← ht] using hf
    rw [heatTrajectory, ite_eq_right ht.ne']
    exact heat_quotient_measurable Γ _ (h t ht).2.1 _ (h t ht).2.2.1 (h t ht).2.2.2.1 f hf
  have hR (t : ℝ) (ht : 0 ≤ t) : ∀ x, heatTrajectory Γ κ f t x ∈ Icc (0 : ℝ) 1 := by
    rcases ht.eq_or_lt with ht | ht
    · simpa [heatTrajectory, ← ht] using hr
    rw [heatTrajectory, ite_eq_right ht.ne']
    exact fun x => old_quotient_heat_output_range Γ _ f hr x
      (heat_projected_probability Γ (h t ht) x)
  have hL' (t : ℝ) (ht : 0 ≤ t) : MemLp (heatTrajectory Γ κ f t) 2 (OrbitSurface.area Γ) := by
    rcases ht.eq_or_lt with ht | ht
    · simpa [heatTrajectory, ← ht] using hL
    rw [heatTrajectory, ite_eq_right ht.ne']
    obtain ⟨hP, hI, hM, hD, hS, hA⟩ := h _ ht
    exact heat_quotient_l2 Γ _ hP hI _ hM hD hS (fun γ => hA γ) f hf hr hL
      (heat_quotient_measurable Γ _ hI _ hM hD f hf)
      (heat_quotient_measurable Γ _ hI _ hM hD _ (hf.pow_const 2))
  have hC := heat_quotient_form_contraction Γ κ k h _ hm hR hL'
    (heat_quotient_semigroup Γ h hp f hf hr) hform
  simpa [heatTrajectory] using hC

/-- The variance interpolation is evaluated on the actual quotient at
both times. There is no optimization over possible interpolating paths. -/
def heatSecondPath (κ : ℝ → ℍ → Measure ℍ) (f : OrbitSurface Γ → ℝ)
    (z : ℍ) (s : ℝ) : ℝ :=
  heatTrajectory Γ κ (fun x => heatTrajectory Γ κ f (1 - s) x ^ 2) s
    (OrbitSurface.projection Γ z)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem heat_quotient_variance (κ : ℝ → ℍ → Measure ℍ) (f : OrbitSurface Γ → ℝ)
    (z : ℍ) (D : ℝ → ℝ)
    (h₀ : D 0 = originalGradientNormSq Γ (oldQuotientHeatOutput Γ (κ 1) f) z)
    (hF : ContinuousOn (heatSecondPath Γ κ f z) (Icc 0 1))
    (hD : ContinuousOn D (Icc 0 1))
    (hF' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (heatSecondPath Γ κ f z) (2 * D t) t)
    (hD' : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ H : ℝ, 0 ≤ H ∧ HasDerivAt D (2 * (H - D t)) t) :
    IntervalIntegrable D volume 0 1 ∧
    oldQuotientHeatOutput Γ (κ 1) (fun q => (f q) ^ 2) (OrbitSurface.projection Γ z) -
      (oldQuotientHeatOutput Γ (κ 1) f (OrbitSurface.projection Γ z)) ^ 2 =
        2 * ∫ t in (0 : ℝ)..1, D t ∧
    ∀ t ∈ Icc (0 : ℝ) 1, originalGradientNormSq Γ (oldQuotientHeatOutput Γ (κ 1) f) z ≤
      Real.exp (2 * t) * D t := by
  simpa [heatSecondPath, heatTrajectory, h₀] using heat_variance_of_bochner _ _ hF hD hF' hD'

end WP.V5.Spectral.PlanarCutoffs

namespace WP.V5.CuspOpening
open WP.V5.Spectral.PlanarCutoffs WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar.ClassicalTargets

set_option maxHeartbeats 1200000 in
-- The weak form uses the original quotient and its particular L² measure.
/-- A local criterion for the existing time-one input in N.3. This is a
reduction. Existence, local heat identities and the infinitesimal form
identification for the hyperbolic heat transition are still required. -/
theorem time_one_of_heat_flow {κ : ℝ → ℍ → Measure ℍ} {k : ℝ → ℍ → ℍ → ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → SymmetricPlaneTransition (κ t) (k t)) (hp : PlaneSemigroupLaw κ)
    (hform : ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
      (f : OrbitSurface Γ → ℝ), Measurable f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      MemLp f 2 (OrbitSurface.area Γ) →
      Tendsto (heatNormSlope (OrbitSurface.area Γ) (heatTrajectory Γ κ f) 0) atTop
        (𝓝 (weakEnergy Γ (fun x => (f x : ℂ)))))
    (hlocal : ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
      (f : OrbitSurface Γ → ℝ), Measurable f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      MemLp f 2 (OrbitSurface.area Γ) → weakEnergy Γ (fun q => (f q : ℂ)) < ⊤ →
      let u := oldQuotientHeatOutput Γ (κ 1) f
      ContDiffOn ℝ 1 (originalRealLift Γ u) upperPlane ∧
      ∀ z : ℍ, ContinuousOn (heatSecondPath Γ κ f z) (Icc 0 1) ∧
        ∃ D : ℝ → ℝ, D 0 = originalGradientNormSq Γ u z ∧ ContinuousOn D (Icc 0 1) ∧
          (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (heatSecondPath Γ κ f z) (2 * D t) t) ∧
          ∀ t ∈ Ioo (0 : ℝ) 1, ∃ H : ℝ, 0 ≤ H ∧ HasDerivAt D (2 * (H - D t)) t) :
    ClassicalHyperbolicHeatTimeOne := by
  obtain ⟨hP, hI, hM, hD, hS, hA⟩ := h 1 zero_lt_one
  refine ⟨κ 1, k 1, hP _, hI, hM, hD, hS, hA, ?_⟩
  intro Γ _ _ f hf hr hl he
  have hL : MemLp f 2 (OrbitSurface.area Γ) :=
    hl.mono hf.aestronglyMeasurable (Eventually.of_forall fun x => by simp)
  obtain ⟨hu, hv⟩ := hlocal Γ f hf hr hL he
  refine ⟨hu, ?_, heat_trajectory_contraction Γ h hp f hf hr hl ?_⟩
  · intro z
    obtain ⟨hF, D, h₀, hd, hF', hD'⟩ := hv z
    exact ⟨D, heat_quotient_variance Γ κ f z D h₀ hF hd hF' hD'⟩
  intro s hs
  rcases (show s = 0 ∨ s = 1 by simpa using hs) with rfl | rfl
  · simpa [heatTrajectory] using hform Γ f hf hr hL
  let u := oldQuotientHeatOutput Γ (κ 1) f
  have hm : Measurable u := heat_quotient_measurable Γ _ hI _ hM hD f hf
  have hR (x : OrbitSurface Γ) : u x ∈ Icc (0 : ℝ) 1 := old_quotient_heat_output_range Γ _ f hr x
    (heat_projected_probability Γ (h 1 zero_lt_one) x)
  have hU : MemLp u 2 (OrbitSurface.area Γ) := heat_quotient_l2 Γ _ hP hI _ hM hD hS
    (fun γ => hA γ) f hf hr hL hm
    (heat_quotient_measurable Γ _ hI _ hM hD _ (hf.pow_const 2))
  have h1 : heatTrajectory Γ κ f 1 = u := by simp [heatTrajectory, u]
  rw [h1]
  refine (hform Γ u hm hR hU).congr' (Eventually.of_forall fun n => ?_)
  have ht : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have ht' := heat_quotient_semigroup Γ h hp f hf hr 1 _ zero_le_one ht
  rw [h1] at ht'
  unfold heatNormSlope
  rw [zero_add, ← ht', h1, show heatTrajectory Γ κ u 0 = u by simp [heatTrajectory],
    heatTrajectory, ite_eq_right ht.ne']

end WP.V5.CuspOpening
