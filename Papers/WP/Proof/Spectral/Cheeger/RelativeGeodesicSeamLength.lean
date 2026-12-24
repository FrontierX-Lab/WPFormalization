import Papers.WP.Proof.Geometry.ActualShortCollarSelection.Displacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTraceLimit
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! The period-one Fermi trace controls the actual normalized Hausdorff
length of the parallel seam on the hyperbolic quotient. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory Filter
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.V5.Stage1.FermiCollar WP.V5.Spectral.ShortCollarSelection
open WP.V5.Spectral.CollarInflation
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

private theorem mul_sinh_le_sinh_mul {c t : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t) :
    c * Real.sinh t ≤ Real.sinh (c * t) := by
  let f (x : ℝ) := Real.sinh (c * x) - c * Real.sinh x
  have hd (x : ℝ) : HasDerivAt f (c * (Real.cosh (c * x) - Real.cosh x)) x := by
    have h := ((Real.hasDerivAt_sinh (c * x)).comp x
      ((hasDerivAt_id x).const_mul c)).sub ((Real.hasDerivAt_sinh x).const_mul c)
    change HasDerivAt f (Real.cosh (c * x) * (c * 1) - c * Real.cosh x) x at h
    convert h using 1; ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    have hcx : x ≤ c * x := by nlinarith
    have hcosh : Real.cosh x ≤ Real.cosh (c * x) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg hx', abs_of_nonneg (hx'.trans hcx)]
      exact hcx
    rw [(hd x).deriv]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr hcosh)
  have h := hm (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr ht) ht
  simpa [f] using h

private theorem diagonal_fermiPoint (a r s : ℝ) :
    diagonal a • fermiPoint r s = fermiPoint r (a + s) := by
  apply UpperHalfPlane.ext_re_im
  · rw [diagonal_smul, UpperHalfPlane.pos_real_re]
    change Real.exp a * (Real.exp s * Real.sinh r / Real.cosh r) =
      Real.exp (a + s) * Real.sinh r / Real.cosh r
    rw [Real.exp_add]
    ring
  · rw [diagonal_smul_im]
    change Real.exp a * (Real.exp s / Real.cosh r) = Real.exp (a + s) / Real.cosh r
    rw [Real.exp_add]
    ring

/-- The normalized longitudinal speed gives a global distance bound for
points on an actual hyperbolic Fermi parallel. -/
theorem dist_fermiPoint_parallel_le (r s t : ℝ) :
    dist (fermiPoint r s) (fermiPoint r t) ≤ Real.cosh r * dist s t := by
  let d := dist (fermiPoint r s) (fermiPoint r t)
  let a := |t - s|
  let c := Real.cosh r
  have hd : 0 ≤ d := dist_nonneg
  have ha : 0 ≤ a := abs_nonneg _
  have hc : 1 ≤ c := Real.one_le_cosh r
  have hmove : diagonal (t - s) • fermiPoint r s = fermiPoint r t := by
    rw [diagonal_fermiPoint, sub_add_cancel]
  have hdist := fermi_diagonal_cosh_displacement (t - s) r s
  rw [hmove] at hdist
  change Real.cosh d = 1 + 2 * Real.sinh ((t - s) / 2) ^ 2 * c ^ 2 at hdist
  have hdouble (x : ℝ) : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have h := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    nlinarith [Real.cosh_sq_sub_sinh_sq (x / 2)]
  have hsinh : Real.sinh (d / 2) ^ 2 = (c * Real.sinh (a / 2)) ^ 2 := by
    rw [hdouble] at hdist
    rw [← show |(t - s) / 2| = a / 2 by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)],
      ← Real.abs_sinh, mul_pow, sq_abs]
    nlinarith only [hdist]
  have ha₂ : 0 ≤ a / 2 := div_nonneg ha zero_le_two
  have hnonneg : 0 ≤ Real.sinh (d / 2) := Real.sinh_nonneg_iff.mpr (div_nonneg hd zero_le_two)
  have hright : 0 ≤ c * Real.sinh (a / 2) :=
    mul_nonneg (zero_le_one.trans hc) (Real.sinh_nonneg_iff.mpr ha₂)
  have he : Real.sinh (d / 2) = c * Real.sinh (a / 2) :=
    (sq_eq_sq₀ hnonneg hright).mp hsinh
  have hle : d / 2 ≤ c * (a / 2) := by
    apply Real.sinh_le_sinh.mp
    rw [he]
    exact mul_sinh_le_sinh_mul hc ha₂
  change d ≤ c * dist s t
  rw [Real.dist_eq, abs_sub_comm]
  change d ≤ c * a
  linarith

/-- Quotient projection keeps the genuine bound on an actual parallel,
including when the parallel wraps around the waist. -/
theorem lipschitz_actual_fermi_parallel (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (A : SL(2, ℝ)) (ell r : ℝ) (hell : 0 ≤ ell) :
    LipschitzWith (Real.toNNReal (ell * Real.cosh r))
      (fun θ : ℝ => actualFermiMap Γ A ell (r, θ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a := fermiPoint r (ell * x)
  let b := fermiPoint r (ell * y)
  have h₀ : 0 ≤ ell * Real.cosh r := mul_nonneg hell (Real.cosh_pos r).le
  change dist (OrbitSurface.projection Γ (A • a)) (OrbitSurface.projection Γ (A • b)) ≤
    (Real.toNNReal (ell * Real.cosh r) : ℝ) * dist x y
  rw [Real.coe_toNNReal _ h₀]
  apply (OrbitSurface.dist_projection_le Γ _ _).trans
  rw [dist_smul]
  calc
    dist a b ≤ Real.cosh r * dist (ell * x) (ell * y) := dist_fermiPoint_parallel_le r _ _
    _ = _ := by
      simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hell]
      ring

/-- The one-dimensional Hausdorff measure of the physical seam is bounded
by the integrated Fermi speed on its angular section. -/
theorem actual_fermi_parallel_hausdorff_le (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (A : SL(2, ℝ)) (ell r : ℝ) (hell : 0 ≤ ell)
    (S : Set ℝ) (hS : S ⊆ Ico 0 1) :
    (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
      ((fun θ : ℝ => actualFermiMap Γ A ell (r, θ)) '' S) ≤
        ENNReal.ofReal (fermiParallelTraceLength ell r S) := by
  have h := (lipschitz_actual_fermi_parallel Γ A ell r hell).hausdorffMeasure_image_le
    (by norm_num : 0 ≤ (1 : ℝ)) S
  rw [ENNReal.rpow_one, hausdorffMeasure_real] at h
  have hSfin : volume S ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := volume (Ico (0 : ℝ) 1))
    · simp [Real.volume_Ico]
    · exact measure_mono hS
  rw [fermiParallelTraceLength_eq ell r hell, ENNReal.ofReal_mul
    (mul_nonneg hell (Real.cosh_pos r).le), Measure.real,
    ENNReal.ofReal_toReal hSfin]
  simpa [ENNReal.ofReal] using h

/-- For an open side meeting the waist in a trace with null frontier,
one of the two strip assignments has actual seam length at most a half
waist length plus any prescribed positive error, for all sufficiently
far terms of the radial sequence. -/
theorem eventually_actual_fermi_surgery_seam_hausdorff_le
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (A : SL(2, ℝ)) (ell : ℝ) (hell : 0 < ell)
    (D : Set (OrbitSurface Γ)) (hD : IsOpen D)
    (hNull : volume (stripAngularTrace (actualFermiMap Γ A ell) (frontier D) 0) = 0)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝 0)) :
    ∃ E : Set (OrbitSurface Γ), (E = Dᶜ ∨ E = closure D) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
          ((fun θ : ℝ => actualFermiMap Γ A ell (τ j, θ)) ''
            stripAngularTrace (actualFermiMap Γ A ell) E (τ j)) ≤
          ENNReal.ofReal (ell / 2 + ε) := by
  let φ := actualFermiMap Γ A ell
  let U := stripAngularTrace φ D 0
  have hφ := actual_fermi_map_continuous Γ A ell
  have hU : MeasurableSet U := measurableSet_Ico.inter
    (hD.preimage (hφ.comp (continuous_const.prodMk continuous_id))).measurableSet
  have hcompl : Ico (0 : ℝ) 1 \ U = stripAngularTrace φ Dᶜ 0 := by
    ext θ
    constructor
    · rintro ⟨hθ, hn⟩
      exact ⟨hθ, fun hDθ => hn ⟨hθ, hDθ⟩⟩
    · rintro ⟨hθ, hn⟩
      exact ⟨hθ, fun hUθ => hn hUθ.2⟩
  obtain ⟨S, hS, _, _, hhalf, _, _⟩ :=
    shorter_fermi_trace Γ A ell hell U hU inter_subset_left
  obtain ⟨hfill, hempty⟩ :=
    tendsto_fermiParallelTraceLength_surgery_seams φ hφ D hD hNull ell hell.le τ hτ
  have hbound (E : Set (OrbitSurface Γ)) (j : ℕ) :=
    actual_fermi_parallel_hausdorff_le Γ A ell (τ j) hell.le
      (stripAngularTrace φ E (τ j)) inter_subset_left
  rcases hS with rfl | hS
  · refine ⟨closure D, Or.inr rfl, fun ε hε => ?_⟩
    filter_upwards [hempty.eventually_lt_const
      (hhalf.trans_lt (lt_add_of_pos_right _ hε))] with j hj
    exact (hbound (closure D) j).trans (ENNReal.ofReal_le_ofReal hj.le)
  · rw [hS, hcompl] at hhalf
    refine ⟨Dᶜ, Or.inl rfl, fun ε hε => ?_⟩
    filter_upwards [hfill.eventually_lt_const
      (hhalf.trans_lt (lt_add_of_pos_right _ hε))] with j hj
    exact (hbound Dᶜ j).trans (ENNReal.ofReal_le_ofReal hj.le)

/-- Choose the assignments simultaneously for finitely many collars. A
single radial sequence realizes the total geometric seam-length budget. -/
theorem eventually_actual_fermi_surgery_seams_sum_le
    {ι : Type*} [Fintype ι] (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (A : ι → SL(2, ℝ)) (ell : ι → ℝ) (hell : ∀ i, 0 < ell i)
    (D : Set (OrbitSurface Γ)) (hD : IsOpen D)
    (hNull : ∀ i, volume (stripAngularTrace (actualFermiMap Γ (A i) (ell i))
      (frontier D) 0) = 0)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝 0)) :
    ∃ E : ι → Set (OrbitSurface Γ), (∀ i, E i = Dᶜ ∨ E i = closure D) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        (∑ i, (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
          ((fun θ : ℝ => actualFermiMap Γ (A i) (ell i) (τ j, θ)) ''
            stripAngularTrace (actualFermiMap Γ (A i) (ell i)) (E i) (τ j))) ≤
          ENNReal.ofReal ((∑ i, ell i / 2) + ε) := by
  classical
  choose E hE hlimit using fun i =>
    eventually_actual_fermi_surgery_seam_hausdorff_le Γ (A i) (ell i)
      (hell i) D hD (hNull i) τ hτ
  refine ⟨E, hE, fun ε hε => ?_⟩
  let error := ε / ((Fintype.card ι : ℝ) + 1)
  have errorPos : 0 < error := div_pos hε (by positivity)
  have hquota : (Fintype.card ι : ℝ) * error ≤ ε := calc
    _ ≤ ((Fintype.card ι : ℝ) + 1) * error :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) errorPos.le
    _ = ε := by dsimp [error]; field_simp
  have hsum : (∑ i, (ell i / 2 + error)) ≤ (∑ i, ell i / 2) + ε := by
    rw [Finset.sum_add_distrib]
    simpa [nsmul_eq_mul] using add_le_add
      (le_refl (∑ i, ell i / 2)) hquota
  have hevent := (Finset.univ : Finset ι).eventually_all.mpr
    (fun i _ => hlimit i error errorPos)
  filter_upwards [hevent] with j hj
  calc
    _ ≤ ∑ i, ENNReal.ofReal (ell i / 2 + error) := Finset.sum_le_sum hj
    _ = ENNReal.ofReal (∑ i, (ell i / 2 + error)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity [hell i])).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hsum

end WP.Spectral.RelativeGeodesic
