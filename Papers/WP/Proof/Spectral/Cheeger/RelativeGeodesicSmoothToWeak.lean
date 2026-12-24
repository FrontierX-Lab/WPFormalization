import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicGlobalDoubleH1
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRealDensity
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCompactEnergy
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Papers.WP.Proof.Geometry.ActualTrimmedPoincare.ActualTrimmedPoincare

/-! The smooth real estimates pass to the true weak H¹ domain of the finite
cut, using the already constructed global even continuation. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter MeasureTheory Set
open scoped _root_.Topology ENNReal NNReal UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.Analysis.RelaxedCheeger

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "ι" => finiteCutEvenIncludePoint Δ hf F hs hd z hz
local notation "μ" => canonicalArea Γ C
local notation "V" => fun v : Space Γ C → ℂ =>
  ∫⁻ x, ENNReal.ofReal (‖v x - (⨍ y, v y ∂μ)‖ ^ 2) ∂μ

include hf hs hd

/-- A variance inequality tested on compact smooth real functions gives
the same bound for all finite-energy real weak functions of the actual cut.
The test estimate may use its full smooth double representative. -/
theorem finiteCut_real_weak_variance_from_smooth_double_tests {k : ℝ≥0∞} (hk : k ≠ ⊤) :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    ∀ (hTest : ∀ (u : Space Γ C → ℝ) {K : ℝ≥0},
      HasCompactSupport u → LipschitzWith K u →
      ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (fun x => (u x : ℂ))) (planeInterior C) →
      (∃ v : OrbitSurface E → ℂ,
        ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift E v) ActualPDE.upperHalfPlaneSet ∧
        u = (fun x => (v (ι x)).re)) →
      k * V (fun x => (u x : ℂ)) ≤ domainWeakEnergy Γ C hI (fun x => (u x : ℂ))),
    ∀ (f : Space Γ C → ℝ) (hfL2 : MemLp f 2 μ) (gx gy : Plane → ℂ),
      WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI (fun x => (f x : ℂ))) gx gy →
      domainGradientEnergy Γ C gx gy < ⊤ →
      k * V (fun x => (f x : ℂ)) ≤ domainGradientEnergy Γ C gx gy := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  intro hTest f hfL2 gx gy hw hfinite
  let u : Space Γ C → ℂ := fun x => (f x : ℂ)
  let U : OrbitSurface E → ℂ := u ∘ finiteCutEvenRetraction Δ hf F hs hd z hz
  have hu : MemLp u 2 μ := Complex.ofRealCLM.comp_memLp' hfL2
  obtain ⟨hL2, dx, dy, hG, _, hE⟩ :=
    finiteCutEvenExtension_h1 Δ hf F hs hd z hz u hu gx gy hw hfinite
  have hWeak : weakEnergy E U < ⊤ := by
    exact (weakEnergy_eq_gradientEnergy E (show IsWeakGradient E U dx dy from hG)).trans_lt hE
  apply finiteCut_real_weak_variance_of_smooth_double_extension Δ hf F hs hd z hz hk hTest
    (ActualOperator.closedDifferentialGraph_singleValued E) f hfL2 gx gy hw
    hfinite.ne U hL2 hWeak
  intro x
  change u (finiteCutEvenRetraction Δ hf F hs hd z hz (ι x)) = _
  rw [finiteCutEvenRetraction_section Δ hf F hs hd z hz x]

/-- A variance inequality tested on compact smooth real functions gives
the same bound for all finite-energy real weak functions of the actual cut. -/
theorem finiteCut_real_weak_variance_from_smooth_tests {k : ℝ≥0∞} (hk : k ≠ ⊤)
    (hTest : ∀ (u : Space Γ C → ℝ) {K : ℝ≥0},
      HasCompactSupport u → LipschitzWith K u →
      ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (fun x => (u x : ℂ))) (planeInterior C) →
      k * V (fun x => (u x : ℂ)) ≤ domainWeakEnergy Γ C hI (fun x => (u x : ℂ)))
    (f : Space Γ C → ℝ) (hfL2 : MemLp f 2 μ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI (fun x => (f x : ℂ))) gx gy)
    (hfinite : domainGradientEnergy Γ C gx gy < ⊤) :
    k * V (fun x => (f x : ℂ)) ≤ domainGradientEnergy Γ C gx gy := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  exact finiteCut_real_weak_variance_from_smooth_double_tests Δ hf F hs hd z hz hk
    (fun u _ hc hLip hSmooth _ => hTest u hc hLip hSmooth) f hfL2 gx gy hw hfinite

/-- The analytic relative Cheeger bound on the original finite cut at
the sharp coefficient used in M.1. The supplied perimeter inequality is
with respect to its literal area and relative relaxed perimeter. -/
theorem finiteCut_real_weak_cheeger_of_relative_perimeter {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hcut : ∀ D : Set (Space Γ C), ∀ hm : MeasurableSet D, ∀ hn : μ D ≠ ⊤,
      μ D ≤ μ univ / 2 → h * μ D ≤ perimeter μ D hm hn)
    (f : Space Γ C → ℝ) (hfL2 : MemLp f 2 μ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI (fun x => (f x : ℂ))) gx gy)
    (hfinite : domainGradientEnergy Γ C gx gy < ⊤) :
    (h ^ (2 : ℕ) / 4) * V (fun x => (f x : ℂ)) ≤ domainGradientEnergy Γ C gx gy := by
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr
    (finiteCutQuotientSurface Δ hf F hs hd z hz).finite_area⟩
  have hk : h ^ (2 : ℕ) / 4 ≠ ⊤ := by
    exact ENNReal.div_ne_top (ENNReal.pow_ne_top hh) (by norm_num)
  apply finiteCut_real_weak_variance_from_smooth_tests Δ hf F hs hd z hz hk
    (f := f) (hfL2 := hfL2) (gx := gx) (gy := gy) (hw := hw) (hfinite := hfinite)
  intro u K hComp hLip hSmooth
  have hplus (c : ℝ) (hc : μ {x | c < u x} ≤ μ univ / 2) :
      ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
        let D := {x | t < max (u x - c) 0 ^ 2}
        ∀ hD : MeasurableSet D, ∀ hfin : μ D ≠ ⊤, h * μ D ≤ perimeter μ D hD hfin := by
    have htMem : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), t ∈ Ioi (0 : ℝ) :=
      ae_restrict_mem measurableSet_Ioi
    filter_upwards [htMem] with t ht
    dsimp
    intro hD hfin
    apply hcut _ hD hfin
    refine (measure_mono (show {x | t < max (u x - c) 0 ^ 2} ⊆ {x | c < u x} from ?_)).trans hc
    intro x hx
    by_contra hxc
    have hneg : u x - c ≤ 0 := sub_nonpos.mpr (le_of_not_gt hxc)
    have ht' : 0 < t := ht
    change t < max _ 0 ^ (2 : ℕ) at hx
    rw [max_eq_right hneg, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hx
    exact ht'.not_gt hx
  have hminus (c : ℝ) (hc : μ {x | u x < c} ≤ μ univ / 2) :
      ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
        let D := {x | t < max (c - u x) 0 ^ 2}
        ∀ hD : MeasurableSet D, ∀ hfin : μ D ≠ ⊤, h * μ D ≤ perimeter μ D hD hfin := by
    have htMem : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), t ∈ Ioi (0 : ℝ) :=
      ae_restrict_mem measurableSet_Ioi
    filter_upwards [htMem] with t ht
    dsimp
    intro hD hfin
    apply hcut _ hD hfin
    refine (measure_mono (show {x | t < max (c - u x) 0 ^ 2} ⊆ {x | u x < c} from ?_)).trans hc
    intro x hx
    by_contra hxc
    have hneg : c - u x ≤ 0 := sub_nonpos.mpr (le_of_not_gt hxc)
    have ht' : 0 < t := ht
    change t < max _ 0 ^ (2 : ℕ) at hx
    rw [max_eq_right hneg, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hx
    exact ht'.not_gt hx
  obtain ⟨c, _, _, hmedian⟩ := finiteCut_c1_compact_median_weak_energy_bound
    Δ hf F hs hd z hz hLip hComp hSmooth hh hplus hminus
  have hu : MemLp u 2 μ := hLip.continuous.memLp_of_hasCompactSupport hComp
  have huC := Complex.ofRealCLM.comp_memLp' hu
  have hvar := complex_average_minimizes_square_mass μ (fun x => (u x : ℂ)) huC (c : ℂ)
  refine (mul_le_mul_of_nonneg_left hvar bot_le).trans ?_
  have hcenter :
      (∫⁻ x, ENNReal.ofReal (‖(u x : ℂ) - (c : ℂ)‖ ^ 2) ∂μ) =
        ∫⁻ x, ENNReal.ofReal ((u x - c) ^ 2) ∂μ := by
    apply lintegral_congr
    intro x
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hcenter]
  exact hmedian

end WP.Spectral.RelativeGeodesic
