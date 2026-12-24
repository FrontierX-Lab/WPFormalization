import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialExterior

/-! On the SAME actual trimmed core the constructed quotient trial is exactly
the original component value. Its actual L2 mass therefore dominates the
full mass-weighted vertex norm; no mean-zero or positive-mode restriction. -/

noncomputable section
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open WP.Geometry.HyperbolicCollar

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

theorem actualGlobalStarTrial_outside_inner_collars (R : F → ℝ) (hR : ∀ c, 0 < R c)
    (a : Components Gamma F → ℂ) (x : OrbitSurface Gamma)
    (hx : ∀ c : F, R c ≤ infDist x (Classes.trace Gamma c.val)) :
    actualGlobalStarTrial Gamma F hs hd R a x = actualCoreBaseline Gamma F a x := by
  classical
  by_cases hc : ∃ c : F, x ∈ classCollar Gamma c.val
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨p, hp, hpx⟩ := actual_class_collar_coordinates Gamma c.val x hc
    have hx' : R c ≤ infDist
        (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c.val).symm p))
          (Classes.trace Gamma c.val) := by simpa only [hpx] using hx c
    have hout : R c ≤ |p.1| := hx'.trans (actual_primitive_frame_distance_le Gamma c.val p)
    rw [← hpx, actualGlobalStarTrial_primitive_frame Gamma F hs hd R a c p hp]
    let w := Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2))
    have hw : 0 < w := ((hR c).trans_le hout).trans hp
    by_cases hz : p.1 ≤ 0
    · have hp0 : p.1 < 0 := by rw [abs_of_nonpos hz] at hout; linarith [hR c]
      rw [clampedComplexHarmonic_left (R c) (hR c) _ _ p
        (by rw [abs_of_nonpos hz] at hout; linarith)]
      exact (actualCoreBaseline_Fermi_negative Gamma F hs hd a c w hw le_rfl p
        ⟨by rw [abs_of_neg hp0] at hp; linarith, hp0⟩).symm
    · have hp0 : 0 < p.1 := not_le.mp hz
      rw [clampedComplexHarmonic_right (R c) (hR c) _ _ p
        (by rw [abs_of_pos hp0] at hout; exact hout)]
      exact (actualCoreBaseline_Fermi_positive Gamma F hs hd a c w hw le_rfl p
        ⟨hp0, by rwa [abs_of_pos hp0] at hp⟩).symm
  · exact actualGlobalStarTrial_outside_collars Gamma F hs hd R a x
      (by simpa only [not_exists] using hc)

theorem actualGlobalStarTrial_trimmed_core_value (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (a : Components Gamma F → ℂ)
    (v : Components Gamma F) (x : OrbitSurface Gamma)
    (hx : x ∈ componentImage Gamma F v ∩ actualTrimmedAmbient Gamma F b) :
    actualGlobalStarTrial Gamma F hs hd (fun c => physicalTrimmingRadius (Classes.length Gamma c) b)
      a x = a v := by
  rw [actualGlobalStarTrial_outside_inner_collars Gamma F hs hd _
    (fun c => physicalTrimmingRadius_pos _ b (Classes.length_pos Gamma c.val) (hb c.val c.property))
    a x]
  · exact actualCoreBaseline_on_component Gamma F a v x hx.1
  · intro c
    exact le_of_not_gt fun hc => hx.2
      (mem_iUnion.mpr ⟨c.val, mem_iUnion.mpr ⟨c.property, hc⟩⟩)

theorem actualGlobalStarTrial_trimmed_core_mass_lower (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (b : ℝ) (hb : ∀ c ∈ F, Classes.length Gamma c < b) (a : Components Gamma F → ℂ) :
    let := finite_components Gamma F hf hs hd
    let := Fintype.ofFinite (Components Gamma F)
    (∑ v : Components Gamma F, OrbitSurface.area Gamma
      (componentImage Gamma F v ∩ actualTrimmedAmbient Gamma F b) * ENNReal.ofReal (‖a v‖ ^ 2)) ≤
      ∫⁻ x, ENNReal.ofReal (‖actualGlobalStarTrial Gamma F hs hd
        (fun c => physicalTrimmingRadius (Classes.length Gamma c) b) a x‖ ^ 2)
          ∂OrbitSurface.area Gamma := by
  classical
  let := finite_components Gamma F hf hs hd
  let := Fintype.ofFinite (Components Gamma F)
  dsimp only
  let C (v : Components Gamma F) := componentImage Gamma F v ∩ actualTrimmedAmbient Gamma F b
  have hC (v : Components Gamma F) : MeasurableSet (C v) :=
    (componentImage_open Gamma F v).measurableSet.inter (actualTrimmedAmbient_measurable Gamma F b)
  have hdisj : Pairwise (fun v w => Disjoint (C v) (C w)) := fun v w hne =>
    (componentImages_disjoint Gamma F hne).mono inter_subset_left inter_subset_left
  have hpoint (x : OrbitSurface Gamma) :
      (∑ v : Components Gamma F, (C v).indicator (fun _ => ENNReal.ofReal (‖a v‖ ^ 2)) x) ≤
        ENNReal.ofReal (‖actualGlobalStarTrial Gamma F hs hd
          (fun c => physicalTrimmingRadius (Classes.length Gamma c) b) a x‖ ^ 2) := by
    by_cases hv : ∃ v, x ∈ C v
    · obtain ⟨v, hv⟩ := hv
      rw [Finset.sum_eq_single v]
      · rw [indicator_of_mem hv,
          actualGlobalStarTrial_trimmed_core_value Gamma F hs hd b hb a v x hv]
      · intro w _ hne
        exact indicator_of_notMem (fun hw => Set.disjoint_left.mp (hdisj hne) hw hv) _
      · exact fun hn => (hn (Finset.mem_univ v)).elim
    · have hz (v : Components Gamma F) :
          (C v).indicator (fun _ => ENNReal.ofReal (‖a v‖ ^ 2)) x = 0 :=
        indicator_of_notMem (fun h => hv ⟨v, h⟩) _
      simp only [hz, Finset.sum_const_zero, zero_le]
  have hmono := lintegral_mono (μ := OrbitSurface.area Gamma) hpoint
  rw [lintegral_finsetSum _ (fun v _ => measurable_const.indicator (hC v))] at hmono
  simpa only [lintegral_indicator (hC _), lintegral_const, Measure.restrict_apply_univ,
    mul_comm] using hmono

end WP.V5.Stage1.FermiCollar
