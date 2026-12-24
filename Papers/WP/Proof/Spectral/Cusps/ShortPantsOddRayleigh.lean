import Papers.WP.Proof.Spectral.Cusps.ShortPantsSaturatedTrial
import Papers.WP.Proof.Spectral.Cusps.ShortPantsCanonicalOddCutoff
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RootFibreArea
import Papers.WP.Proof.Geometry.ActualFiniteCutGaussBonnet

/-! The actual signed distance trial on the complete pants double
has the paper's Rayleigh bound (6s). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set Metric MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "ho" => finiteCutEvenBase Δ F z hz
local notation "hi" => pieceDomain_invariant Δ F z
local notation "hc" => pieceDomain_closed Δ F z
local notation "hconv" => pieceDomain_geodesicallyConvex Δ F z
local notation "hgeo" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "B" => boundary (pieceGroup Δ F z) (pieceDomain Δ F z)
local notation "P" => (finiteCutEvenIncludePoint Δ hf F hs hd z hz :
  Space (pieceGroup Δ F z) (pieceDomain Δ F z) → OrbitSurface E)

/-- The actual double of an Euler −1 piece with a single true short seam
has its odd saturated distance trial with the original Rayleigh bound. -/
theorem exists_actual_short_pants_double_odd_weak_trial
    (hB : (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)).Nonempty)
    (hχ : finiteCutBettiEuler Δ hf F hs hd z hz = -1)
    (i : BoundaryWall (pieceDomain Δ F z)) :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    letI : Nonempty B := hB.to_subtype
    let σ := wallEvenSwap Γ C z ho hi hc hconv hgeo i
    ∀ c : Classes.Primitive E, P '' B = Classes.trace E c →
      Classes.length E c ≤ 1/48 →
      ∃ f : OrbitSurface E → ℝ,
        Involutive σ ∧ LipschitzWith 1 f ∧ (∀ x, f (σ x) = -f x) ∧
        (∀ x, |f x| ≤ 1) ∧
        9 ≤ (∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂OrbitSurface.area E) ∧
        weakEnergy E (fun p => (f p : ℂ)) ≤ ENNReal.ofReal (6 * Classes.length E c) *
          ∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂OrbitSurface.area E := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  let : Nonempty B := hB.to_subtype
  intro _ c hSeam hlen
  obtain ⟨f,hInv,hLip,hOdd,_,hDist⟩ :=
    exists_finiteCutEven_signed_distance_cutoff_at_wall Δ hf F hs hd z hz hB i
  let μ := OrbitSurface.area E
  let s := Classes.length E c
  let k := 2 * s * Real.sinh 1
  let U : Set (OrbitSurface E) := {x | infDist x (Classes.trace E c) ≤ 1}
  let m := ∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂μ
  let w := weakEnergy E (fun p => (f p : ℂ))
  have hs0 : 0 < s := Classes.length_pos E c
  have hk0 : 0 ≤ k := by positivity
  have hU : IsClosed U := isClosed_le (continuous_infDist_pt _) continuous_const
  have hSat (x : OrbitSurface E) : |f x| = min 1 (infDist x (Classes.trace E c)) := by
    have h := hDist x
    rw [hSeam] at h
    exact h
  have hBound (x : OrbitSurface E) : |f x| ≤ 1 :=
    (hSat x).trans_le (min_le_left ..)
  have hOne (x : OrbitSurface E) (hx : x ∉ U) : |f x| = 1 := by
    rw [hSat, min_eq_left]
    exact (lt_of_not_ge hx).le
  have hUArea : μ U ≤ ENNReal.ofReal k := actual_primitive_root_fibre_area_le E c 1
  have hmFin := finiteCutEven_finite_area Δ hf F hs hd z hz
  have hUFin : μ U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUArea
  have hUcompFin : μ Uᶜ ≠ ⊤ := ne_top_of_le_ne_top hmFin (measure_mono (subset_univ _))
  have hTotal : (μ univ).toReal = 4 * Real.pi := by
    have h := finiteCutEvenComplete_gauss_bonnet Δ hf F hs hd z hz
    rw [finiteCutEven_double_euler Δ hf F hs hd z hz hB,hχ] at h
    change (μ univ).toReal = _ at h
    convert h using 1
    push_cast
    ring
  have hUreal : (μ U).toReal ≤ k := by
    simpa only [ENNReal.toReal_ofReal hk0] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hUArea
  have hComp : 4 * Real.pi - k ≤ (μ Uᶜ).toReal := by
    have h := congrArg ENNReal.toReal (measure_add_measure_compl hU.measurableSet (μ := μ))
    rw [ENNReal.toReal_add hUFin hUcompFin,hTotal] at h
    linarith
  have hmLe : μ Uᶜ ≤ m := by
    have hSub : μ Uᶜ = ∫⁻ p in Uᶜ, ENNReal.ofReal (f p ^ 2) ∂μ := by
      have hp : ∀ᵐ p ∂μ.restrict Uᶜ, ENNReal.ofReal (f p ^ 2) = 1 := by
        filter_upwards [ae_restrict_mem hU.measurableSet.compl] with p hp
        rw [← sq_abs, hOne p hp]
        norm_num
      rw [lintegral_congr_ae hp, lintegral_const, one_mul, Measure.restrict_apply_univ]
    rw [hSub]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hmFin' : m ≠ ⊤ := by
    apply ne_top_of_le_ne_top hmFin
    calc
      m ≤ ∫⁻ _ : OrbitSurface E, (1 : ℝ≥0∞) ∂μ := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (f x ^ 2) ≤ 1
        rw [← sq_abs]
        exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ (abs_nonneg _) (hBound x))
      _ = _ := by rw [lintegral_const,one_mul]
  have hmReal : 4 * Real.pi - k ≤ m.toReal :=
    hComp.trans (ENNReal.toReal_mono hmFin' hmLe)
  have hW : w ≤ 18 * ENNReal.ofReal k := by
    refine (actual_saturated_cutoff_weakEnergy_le E hLip U hU hOne).trans ?_
    exact mul_le_mul' le_rfl hUArea
  have hWFin : w ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num)
    ENNReal.ofReal_ne_top) hW
  have hWR : w.toReal ≤ 18 * k := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num)
      ENNReal.ofReal_ne_top) hW
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal hk0] using h
  have hSinh : Real.sinh 1 < 3/2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_one_lt_d9,Real.exp_pos (-1)]
  have hk : k ≤ 3*s := by
    dsimp [k]
    nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hSinh.le)]
  have hm9 : 9 ≤ m.toReal := by
    linarith [show s ≤ 1/48 from hlen,Real.pi_gt_three]
  have hRay : w.toReal ≤ (6*s) * m.toReal := calc
    _ ≤ 18*k := hWR
    _ ≤ 18*(3*s) := mul_le_mul_of_nonneg_left hk (by norm_num)
    _ = (6*s)*9 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm9 (by positivity)
  have hM9 := ENNReal.ofReal_le_ofReal hm9
  rw [ENNReal.ofReal_toReal hmFin', ENNReal.ofReal_ofNat] at hM9
  have hRayN := ENNReal.ofReal_le_ofReal hRay
  rw [ENNReal.ofReal_toReal hWFin,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hmFin'] at hRayN
  exact ⟨f,hInv,hLip,hOdd,hBound,hM9,hRayN⟩

end WP.V5.Spectral.ShortPantsResidual
