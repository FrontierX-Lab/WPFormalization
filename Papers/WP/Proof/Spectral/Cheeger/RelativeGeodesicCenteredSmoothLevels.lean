import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCenteredCoarea
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularCheeger

/-! Regular levels of compact smooth tests give the original centered L¹
slope inequality under the geometric length comparison. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Filter MeasureTheory WP.Analysis.MetricRelaxation WP.Analysis.RelaxedCheeger
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.External.Classical
open WP.V5.Task2.CriticalMoving
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups _root_.Topology

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "ν" => canonicalArea Γ C
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz

private theorem centeredL1Mass_add_const (u : X → ℝ) (a : ℝ) :
    centeredL1Mass ν (fun x => u x + a) = centeredL1Mass ν u := by
  unfold centeredL1Mass
  calc
    (⨅ c : ℝ, ∫⁻ x, ‖u x + a - c‖ₑ ∂ν) =
        ⨅ c : ℝ, ∫⁻ x, ‖u x + a - (c + a)‖ₑ ∂ν :=
      ((Equiv.addRight a).surjective.iInf_comp
        (fun c : ℝ => ∫⁻ x, ‖u x + a - c‖ₑ ∂ν)).symm
    _ = _ := by simp only [add_sub_add_right_eq_sub]

omit [IsCancelSMul Δ ℍ] in
private theorem localSlope_add_const (u : X → ℝ) (a : ℝ) (x : X) :
    localSlope (fun y => u y + a) x = localSlope u x := by
  unfold localSlope
  simp only [add_sub_add_right_eq_sub]

private theorem min_area_eq_ofReal_smallerSideArea [IsFiniteMeasure ν]
    {D : Set X} (hD : MeasurableSet D) :
    min (ν D) (ν Dᶜ) = ENNReal.ofReal (smallerSideArea Γ C D) := by
  have htotal := congrArg ENNReal.toReal (measure_add_measure_compl (μ := ν) hD)
  rw [ENNReal.toReal_add (measure_ne_top ν D) (measure_ne_top ν Dᶜ)] at htotal
  have hcompl : (ν Dᶜ).toReal = (ν univ).toReal - (ν D).toReal := by linarith only [htotal]
  change min (ν D) (ν Dᶜ) = ENNReal.ofReal
    (min ((ν D).toReal) ((ν univ).toReal - (ν D).toReal))
  rw [← hcompl]
  rcases le_total (ν D) (ν Dᶜ) with h | h
  · rw [min_eq_left h, min_eq_left (ENNReal.toReal_mono (measure_ne_top ν Dᶜ) h),
      ENNReal.ofReal_toReal (measure_ne_top ν D)]
  · rw [min_eq_right h, min_eq_right (ENNReal.toReal_mono (measure_ne_top ν D) h),
      ENNReal.ofReal_toReal (measure_ne_top ν Dᶜ)]

include hf hs hd hz in
/-- On the same finite cut, a length comparison for all finite smooth
relative cuts gives the sharp centered L¹ estimate on compact smooth tests. -/
theorem finiteCut_centeredL1Mass_bound_of_smooth_relative_cuts {h : ℝ≥0∞}
    (hsard : ScalarPlanarSard) (hlevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    (hh : h ≠ ⊤)
    (hcut : ∀ D : Set X, SmoothRelativeCut Γ C D →
      h * ENNReal.ofReal (smallerSideArea Γ C D) ≤ relativeCutLength Γ C D)
    (u : X → ℝ) {K : ℝ≥0} (hLip : LipschitzWith K u) (hcomp : HasCompactSupport u)
    (hsmooth : ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (fun x => (u x : ℂ))) (planeInterior C))
    (φ : ℂ → ℝ) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ ActualPDE.upperHalfPlaneSet)
    (hval : ∀ w : ℍ, w ∈ C → φ (w : ℂ) = u ((Q).project w)) :
    h * centeredL1Mass ν u ≤ ∫⁻ x, localSlope u x ∂ν := by
  classical
  let : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr (Q).finite_area⟩
  obtain ⟨a, ha⟩ := hcomp.exists_bound_of_continuous hLip.continuous
  let v : X → ℝ := fun x => u x + a
  have hLipV : LipschitzWith K v := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [v, Real.dist_eq, add_sub_add_right_eq_sub] using hLip.dist_le_mul x y
  have hv₀ (x : X) : 0 ≤ v x := by
    have hx := ha x
    rw [Real.norm_eq_abs] at hx
    change 0 ≤ u x + a
    linarith only [(abs_le.mp hx).1]
  have hreg := ae_regularRelativeLevel C (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    hsard φ hφ
  have hne : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by
    rw [ae_iff]
    simp
  have hlevelsAE : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), t - a ≠ 0 ∧
      RegularRelativeLevel C φ (t - a) :=
    ae_restrict_of_ae ((measurePreserving_sub_right (volume : Measure ℝ) a).quasiMeasurePreserving.ae
      (hne.and hreg))
  rw [← centeredL1Mass_add_const Δ F z u a]
  simp_rw [← localSlope_add_const Δ F z u a]
  refine centeredL1Mass_bound_of_perimeter_coarea ν ((Q).project z) hLipV hv₀ hh ?_
  filter_upwards [hlevelsAE] with t ht
  dsimp only
  let r := t - a
  let D := {x : X | r < u x}
  have hD : MeasurableSet D := measurableSet_lt measurable_const hLip.continuous.measurable
  have heq : {x | t < v x} = D := by
    ext x
    change t < u x + a ↔ t - a < u x
    constructor <;> intro ht <;> linarith only [ht]
  let P (A : Set X) := if hA : MeasurableSet A then perimeter ν A hA (measure_ne_top ν A) else 0
  have hMeasV : MeasurableSet {x | t < v x} :=
    measurableSet_lt measurable_const hLipV.continuous.measurable
  have hPv : P {x | t < v x} = perimeter ν {x | t < v x} hMeasV (measure_ne_top ν _) :=
    dite_eq_left hMeasV
  rw [← hPv, heq, min_area_eq_ofReal_smallerSideArea Δ F z hD,
    show P D = perimeter ν D hD (measure_ne_top ν D) from dite_eq_left hD]
  have hSmoothCut := finiteCut_smoothRelativeCut_superlevel Δ hf F hs hd z hz hlevels
    u hLip.continuous hcomp φ r ht.1 hφ hval ht.2
  refine (hcut D hSmoothCut).trans ?_
  unfold relativeCutLength
  rw [finiteCut_relativeInterior_eq Δ F z hz]
  refine finiteCut_regular_level_interior_length_le_relaxed_perimeter Δ F z hz
    u hLip.continuous r hsmooth ?_ hD (measure_ne_top ν D)
  let f := finiteCutComplexRealLevelLift Δ F z hz u
  have he (w : ℍ) (hw : w ∈ C) : φ (w : ℂ) = f (w : ℂ) := by
    rw [hval w hw]
    change u ((Q).project w) = (domainPlaneLift Γ C hI (fun x => (u x : ℂ)) (w.re, w.im)).re
    rw [domainPlaneLift_coords]
    rfl
  intro w hw hwlevel
  have hEq : φ =ᶠ[𝓝 (w : ℂ)] f := by
    have ho : IsOpen (((↑) : ℍ → ℂ) '' interior C) :=
      UpperHalfPlane.isOpenEmbedding_coe.isOpenMap (interior C) isOpen_interior
    refine mem_of_superset (ho.mem_nhds ⟨w, hw, rfl⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact he p (interior_subset hp)
  rw [← hEq.fderiv_eq]
  exact ht.2.1 w (interior_subset hw) ((he w (interior_subset hw)).trans hwlevel)

end WP.Spectral.RelativeGeodesic
