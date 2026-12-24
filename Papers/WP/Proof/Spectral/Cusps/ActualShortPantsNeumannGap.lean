import Papers.WP.Proof.Spectral.Cusps.ShortPantsEvenTrial
import Papers.WP.Proof.Spectral.Cusps.ShortPantsTwoParityMinmax
import Papers.WP.Proof.Spectral.Cusps.ShortPantsDoubleSpectrum
import Papers.WP.Proof.Spectral.Cusps.ActualCuspAtlasNoncompact

/-! The original Neumann bound (14.14), deduced from the one strictly
positive subquarter slot on the true boundaryless double. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.CuspOpening
open WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.Spectral.FilledL2Transfer

private theorem mean_zero_mem_laplacian_ker_orthogonal
    (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea G)]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph G))
    (u : OrbitSurface G → ℂ) (hu : MemLp u 2 (OrbitSurface.area G))
    (h0 : (∫ p, u p ∂OrbitSurface.area G) = 0) :
    hu.toLp u ∈ (ActualOperator.laplacian G hG).kerᗮ := by
  have hker : eigenspace (ActualOperator.laplacian G hG) 0 =
      (ActualOperator.laplacian G hG).ker := by simp [eigenspace,LinearPMap.ker]
  rw [← hker,ActualOperator.zero_eigenspace_eq_constants G hG]
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  rw [L2.inner_def]
  have hconst : (ActualOperator.oneL2 G : OrbitSurface G → ℂ) =ᵐ[OrbitSurface.area G]
      (fun _ => 1) :=
    MemLp.coeFn_toLp (memLp_const _)
  have hInt : (fun p => inner ℂ (ActualOperator.oneL2 G p) ((hu.toLp u) p))
      =ᵐ[OrbitSurface.area G] u := by
    filter_upwards [hconst,hu.coeFn_toLp] with p hp hpu
    rw [hp,hpu,RCLike.inner_apply,map_one,mul_one]
  rw [integral_congr_ae hInt,h0]

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "A" => canonicalArea Γ C
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "ho" => finiteCutEvenBase Δ F z hz
local notation "hi" => pieceDomain_invariant Δ F z
local notation "hc" => pieceDomain_closed Δ F z
local notation "hconv" => pieceDomain_geodesicallyConvex Δ F z
local notation "hgeo" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "P" => (finiteCutEvenIncludePoint Δ hf F hs hd z hz : Space Γ C → OrbitSurface E)

/-- The uniform centered gap (14.14) on the original short pants.
The premises identify its actual cusp, Euler value and sole short
geodesic seam after doubling. The energy is the original weak Neumann
energy, for an arbitrary representative in its L² carrier. -/
theorem actual_short_pants_neumann_gap
    (hB : (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)).Nonempty)
    (hχ : finiteCutBettiEuler Δ hf F hs hd z hz = -1)
    (p : ParabolicCuspClass Γ) :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    ∀ c : Classes.Primitive E, P '' B = Classes.trace E c →
      Classes.length E c ≤ 1/48 →
      ∀ (u : Space Γ C → ℂ) (hu : MemLp u 2 A),
        quotientCenteredSquareMass Γ C u (⨍ x,u x ∂A) ≤
          4 * neumannFormEnergy Γ C hI (hu.toLp u) := by
  classical
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  let : Nonempty B := hB.to_subtype
  intro c hSeam hShort u hu
  let M := quotientCenteredSquareMass Γ C u (⨍ x,u x ∂A)
  let N := neumannFormEnergy Γ C hI (hu.toLp u)
  change M ≤ 4*N
  by_contra! hFail
  have hNFin : N ≠ ⊤ := by
    intro hn
    rw [hn, ENNReal.mul_top (by norm_num)] at hFail
    exact (not_top_lt hFail)
  obtain ⟨i⟩ := exists_wall_of_boundary_nonempty Γ C hi hgeo hB
  obtain ⟨w,hw,hwEven,hwMean,hwMass,hwEnergy,gx,gy,hWg⟩ :=
    actual_short_pants_centered_even_trial Δ hf F hs hd z hz hB hχ i u hu hNFin.lt_top
  obtain ⟨f,hInv,hLip,hOdd,hBound,hM9,hRay⟩ :=
    exists_actual_short_pants_double_odd_weak_trial Δ hf F hs hd z hz hB hχ i c hSeam hShort
  let σ := wallEvenSwap Γ C z ho hi hc hconv hgeo i
  let μ := OrbitSurface.area E
  let : IsFiniteMeasure (ActualPDE.surfaceArea E) :=
    ⟨lt_top_iff_ne_top.mpr (finiteCutEven_finite_area Δ hf F hs hd z hz)⟩
  let g : OrbitSurface E → ℂ := fun x => (f x : ℂ)
  have hg : MemLp g 2 μ :=
    MemLp.of_bound (Complex.continuous_ofReal.comp hLip.continuous).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        simpa only [g, Complex.norm_real, Real.norm_eq_abs] using hBound x)
  have hgOdd (x : OrbitSurface E) : g (σ x) = -g x := by
    change (f (σ x) : ℂ) = -(f x : ℂ)
    exact_mod_cast hOdd x
  have hgGrad := old_opening_plane_lift_weak_gradient E hLip
  have hMP : MeasurePreserving σ μ μ := wallEvenSwap_measurePreserving Γ C z ho hi hc hconv hgeo i
  have hPro (x : ℍ) : σ (OrbitSurface.projection E x) =
      OrbitSurface.projection E (frameReflection (wallFrame C z ho i) x) := by
    rw [← reflectionLift_action]
    exact wallEvenSwap_project Γ C z ho hi hc hconv hgeo i x
  have hReflection : ∀ φ : OrbitSurface E → ℂ, weakEnergy E (φ ∘ σ) = weakEnergy E φ :=
    actual_reflection_weakEnergy_eq E (wallFrame C z ho i) σ hInv hPro
  let hG := ActualOperator.closedDifferentialGraph_singleValued E
  have hwPerp := mean_zero_mem_laplacian_ker_orthogonal E hG w hw hwMean
  have hgPerp : hg.toLp g ∈ (ActualOperator.laplacian E hG).kerᗮ := by
    have hker : eigenspace (ActualOperator.laplacian E hG) 0 =
        (ActualOperator.laplacian E hG).ker := by simp [eigenspace,LinearPMap.ker]
    rw [← hker,ActualOperator.zero_eigenspace_eq_constants E hG]
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    exact actual_even_odd_inner_zero E σ hMP (fun _ => (1:ℂ)) g (memLp_const _) hg
      (fun _ => rfl) hgOdd
  have hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface E)) := by
    intro hCompact
    let a := cuspClassPrimitive Γ p
    let b : E := wallEvenSLInclusion Γ C z ho a.val
    have hb : b ≠ 1 := by
      intro he
      apply a.property.1
      exact Subtype.ext (congrArg (fun x : E => (x : SL(2,ℝ))) he)
    have hDomain : IsCompact (imageDomain E univ) := by rwa [imageDomain_univ]
    have ht := nonidentity_abs_trace_gt_two E univ UpperHalfPlane.I
      (univInvariant E) univGeodesicallyConvex (mem_univ _) hDomain b hb
    exact (lt_irrefl (2 : ℝ)) (a.property.2.1 ▸ ht)
  have hgMass : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) = ENNReal.ofReal (‖hg.toLp g‖ ^ 2) := by
    rw [← raw_mass_eq_ofReal_toLp_norm_sq μ g hg]
    apply lintegral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change ENNReal.ofReal (f x ^ 2) = ENNReal.ofReal (‖g x‖ ^ 2)
      rw [show ‖g x‖ = |f x| by simp [g,Real.norm_eq_abs],sq_abs]
  have hg0 : hg.toLp g ≠ 0 := by
    intro h
    rw [hgMass,h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero] at hM9
    norm_num at hM9
  have hMpos : 0 < M := lt_of_le_of_lt bot_le hFail
  have hMFin : M ≠ ⊤ := by
    have hMass : 2*M = ENNReal.ofReal (‖hw.toLp w‖ ^ 2) := hwMass.symm
    exact ne_top_of_le_ne_top (hMass.trans_ne ENNReal.ofReal_ne_top)
      (by simpa only [one_mul] using mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 2) (le_rfl : M ≤ M))
  have hw0 : hw.toLp w ≠ 0 := by
    intro h
    have hp : 0 < (2 : ℝ≥0∞) * M := ENNReal.mul_pos (by norm_num) hMpos.ne'
    rw [← hwMass,h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero] at hp
    exact (lt_irrefl _ hp)
  have hMR : 0 < M.toReal := ENNReal.toReal_pos hMpos.ne' hMFin
  have hNR : 4*N.toReal < M.toReal := by
    have h := ENNReal.toReal_strict_mono hMFin hFail
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at h
  have hwNorm : ‖hw.toLp w‖ ^ 2 = 2*M.toReal := by
    have h := congrArg ENNReal.toReal hwMass
    rwa [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_ofNat] at h
  let s := Classes.length E c
  let t := max (6*s) (N.toReal/M.toReal)
  have hSpos : 0 < s := Classes.length_pos E c
  have ht : 0 < t := (by positivity : 0 < 6*s).trans_le (le_max_left ..)
  have ht' : t < 1/4 := by
    apply max_lt
    · linarith [show s ≤ 1/48 from hShort]
    · exact (div_lt_iff₀ hMR).mpr (by linarith)
  have hwRay : weakEnergy E w ≤ ENNReal.ofReal (t * ‖hw.toLp w‖ ^ 2) := by
    refine hwEnergy.trans ?_
    change 2*N ≤ ENNReal.ofReal (t * ‖hw.toLp w‖ ^ 2)
    rw [hwNorm,show (2 : ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,
      ← ENNReal.ofReal_toReal hNFin,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    have ht₂ := (div_le_iff₀ hMR).mp (le_max_right (6*s) (N.toReal/M.toReal))
    linarith
  have hgRay : weakEnergy E g ≤ ENNReal.ofReal (t * ‖hg.toLp g‖ ^ 2) := by
    apply hRay.trans
    rw [hgMass,← ENNReal.ofReal_mul (by positivity : 0 ≤ 6*s)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  have htwo := actual_even_odd_trials_force_two_positive_modes E hG hNC σ hMP hReflection
    w g hw hg hw0 hg0 hwPerp hgPerp hWg hgGrad hwEven hgOdd t ht ht' hwRay hgRay
  have hone :=
    actual_short_pants_double_positive_point_count_le_one Δ hf F hs hd z hz hB hχ hG t ht'
  exact (by norm_num : ¬ (2 : ℝ≥0∞) ≤ 1) (htwo.trans hone)

end WP.V5.Spectral.ShortPantsResidual
