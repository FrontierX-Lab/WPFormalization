import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialL2Map
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialCoreMass

/-! The constructed function's actual square mass is the norm of its own
L2 class. The same masked component areas therefore give the true norm
lower bound for the actual linear trial map, including its constant mode. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

theorem actualGlobalStarTrial_L2_mass_identity (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (R : F → ℝ) (hR : ∀ c, 0 < R c) (a : Components Gamma F → ℂ) :
    (∫⁻ x, ENNReal.ofReal (‖actualGlobalStarTrial Gamma F hs hd R a x‖ ^ 2)
        ∂OrbitSurface.area Gamma) =
      ENNReal.ofReal (‖actualGlobalStarTrialL2Map Gamma F hs hd hf R hR a‖ ^ 2) := by
  let u := actualGlobalStarTrialL2Map Gamma F hs hd hf R hR a
  have hae : u =ᵐ[OrbitSurface.area Gamma] actualGlobalStarTrial Gamma F hs hd R a :=
    (actualGlobalStarTrial_memLp Gamma F hs hd hf R hR a).coeFn_toLp
  have hn : (∫ y, ‖u y‖ ^ 2 ∂OrbitSurface.area Gamma) = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  calc
    _ = ∫⁻ y, ENNReal.ofReal (‖u y‖ ^ 2) ∂OrbitSurface.area Gamma :=
      lintegral_congr_ae (hae.mono fun y hy =>
        congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) hy.symm)
    _ = ENNReal.ofReal (∫ y, ‖u y‖ ^ 2 ∂OrbitSurface.area Gamma) :=
      (ofReal_integral_eq_lintegral_ofReal (Lp.memLp u).norm.integrable_sq
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
    _ = _ := congrArg ENNReal.ofReal hn

theorem actualGlobalStarTrial_trimmed_norm_lower (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (b : ℝ) (hb : ∀ c ∈ F, Classes.length Gamma c < b) (a : Components Gamma F → ℂ) :
    let := finite_components Gamma F hf hs hd
    let := Fintype.ofFinite (Components Gamma F)
    let R := fun c : F => physicalTrimmingRadius (Classes.length Gamma c) b
    let hR := fun c : F => physicalTrimmingRadius_pos _ b (Classes.length_pos Gamma c.val)
      (hb c.val c.property)
    (∑ v : Components Gamma F, (OrbitSurface.area Gamma
      (componentImage Gamma F v ∩ actualTrimmedAmbient Gamma F b)).toReal * ‖a v‖ ^ 2) ≤
      ‖actualGlobalStarTrialL2Map Gamma F hs hd hf R hR a‖ ^ 2 := by
  let := finite_components Gamma F hf hs hd
  let := Fintype.ofFinite (Components Gamma F)
  let : IsFiniteMeasure (OrbitSurface.area Gamma) := ⟨lt_top_iff_ne_top.mpr hf⟩
  dsimp only
  have h := actualGlobalStarTrial_trimmed_core_mass_lower Gamma F hs hd hf b hb a
  rw [actualGlobalStarTrial_L2_mass_identity Gamma F hs hd hf _
    (fun c => physicalTrimmingRadius_pos _ b (Classes.length_pos Gamma c.val)
      (hb c.val c.property)) a] at h
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_sum (fun v _ => ENNReal.mul_ne_top (measure_ne_top _ _)
    ENNReal.ofReal_ne_top), ENNReal.toReal_ofReal (sq_nonneg _)] at hr
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] using hr

end WP.V5.Stage1.FermiCollar
