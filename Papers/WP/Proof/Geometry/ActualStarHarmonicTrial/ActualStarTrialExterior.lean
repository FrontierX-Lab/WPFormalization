import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialL2

/-! The trial is genuinely constant off the inner collars. The exterior is
an actual open metric subset of the original quotient, not an assumed cover.
The physical finite-width margin supplies global continuity. -/

noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicCompactCore
open Axial Axial.Classification Axial.CyclicCoordinates

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

theorem actual_class_collar_coordinates (c : Classes.Primitive Gamma)
    (x : OrbitSurface Gamma) (hx : x ∈ classCollar Gamma c) :
    ∃ p : Plane, |p.1| < Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2)) ∧
      OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c).symm p) = x := by
  let := cyclic_discreteTopology (classDeck Gamma c) (classDeck_hyperbolic Gamma c)
  rw [← actual_standard_cyclic_collar_eq_classCollar] at hx
  obtain ⟨y, hy⟩ := hx
  obtain ⟨z, hz⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers (classDeck Gamma c)) y.val
  have hp := y.property
  change infDist y.val _ < _ at hp
  rw [← hz, actual_cyclic_distance_Fermi, original_class_deck_length] at hp
  refine ⟨actualPrimitiveFermiChart Gamma c z, hp, ?_⟩
  rw [Homeomorph.symm_apply_apply]
  simpa only [← hz, cyclicInclusion_projection] using hy

theorem actual_primitive_frame_distance_le (c : Classes.Primitive Gamma) (p : Plane) :
    infDist (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c).symm p))
      (Classes.trace Gamma c) ≤ |p.1| := by
  have ht := representedAxis_projected_trace_eq Gamma (Classes.representative Gamma c)
    (classDeck Gamma c) (classDeck_hyperbolic Gamma c)
    ((deckEquiv Gamma).apply_symm_apply _).symm
  change infDist _ (OrbitSurface.projection Gamma '' range
    (Classes.representative Gamma c).axis) ≤ _
  rw [ht]
  have h := infDist_projection_image_le Gamma ((actualPrimitiveFermiChart Gamma c).symm p)
    (range (hyperbolicAxis (classDeck Gamma c) (classDeck_hyperbolic Gamma c))) (range_nonempty _)
  rw [actual_upstairs_distance_Fermi] at h
  change _ ≤ |((actualPrimitiveFermiChart Gamma c)
    ((actualPrimitiveFermiChart Gamma c).symm p)).1| at h
  rwa [Homeomorph.apply_symm_apply] at h

variable (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

def actualStarTrialExterior (R : F → ℝ) : Set (OrbitSurface Gamma) :=
  {x | ∀ c : F, R c < infDist x (Classes.trace Gamma c.val)}

omit [IsCancelSMul Gamma ℍ] in
theorem actualStarTrialExterior_open (R : F → ℝ) :
    IsOpen (actualStarTrialExterior Gamma F R) := by
  have he : actualStarTrialExterior Gamma F R =
      ⋂ c : F, {x | R c < infDist x (Classes.trace Gamma c.val)} := by
    ext x
    simp only [actualStarTrialExterior, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_infDist_pt _)

omit [IsCancelSMul Gamma ℍ] in
theorem actualStarTrialExterior_subset_complement (R : F → ℝ) (hR : ∀ c, 0 < R c) :
    actualStarTrialExterior Gamma F R ⊆ complement Gamma F := by
  intro x hx hcut
  obtain ⟨c, hc, hxc⟩ := hcut
  have h := hx ⟨c, hc⟩
  rw [infDist_zero_of_mem hxc] at h
  exact (not_lt_of_ge (hR ⟨c, hc⟩).le) h

theorem actualGlobalStarTrial_on_exterior (R : F → ℝ) (hR : ∀ c, 0 < R c)
    (a : Components Gamma F → ℂ) (x : OrbitSurface Gamma)
    (hx : x ∈ actualStarTrialExterior Gamma F R) :
    actualGlobalStarTrial Gamma F hs hd R a x = actualCoreBaseline Gamma F a x := by
  classical
  by_cases hc : ∃ c : F, x ∈ classCollar Gamma c.val
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨p, hp, hpx⟩ := actual_class_collar_coordinates Gamma c.val x hc
    have hx' : R c < infDist
        (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c.val).symm p))
          (Classes.trace Gamma c.val) := by simpa only [hpx] using hx c
    have hout : R c < |p.1| := hx'.trans_le (actual_primitive_frame_distance_le Gamma c.val p)
    rw [← hpx, actualGlobalStarTrial_primitive_frame Gamma F hs hd R a c p hp]
    let w := Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2))
    have hw : 0 < w := (hR c).trans (hout.trans hp)
    by_cases hz : p.1 ≤ 0
    · have hp0 : p.1 < 0 := by rw [abs_of_nonpos hz] at hout; linarith [hR c]
      rw [clampedComplexHarmonic_left (R c) (hR c) _ _ p
        (by rw [abs_of_nonpos hz] at hout; linarith)]
      exact (actualCoreBaseline_Fermi_negative Gamma F hs hd a c w hw le_rfl p
        ⟨by rw [abs_of_neg hp0] at hp; linarith, hp0⟩).symm
    · have hp0 : 0 < p.1 := not_le.mp hz
      rw [clampedComplexHarmonic_right (R c) (hR c) _ _ p
        (by rw [abs_of_pos hp0] at hout; exact hout.le)]
      exact (actualCoreBaseline_Fermi_positive Gamma F hs hd a c w hw le_rfl p
        ⟨hp0, by rwa [abs_of_pos hp0] at hp⟩).symm
  · exact actualGlobalStarTrial_outside_collars Gamma F hs hd R a x
      (by simpa only [not_exists] using hc)

theorem actualGlobalStarTrial_continuous (R : F → ℝ) (hR : ∀ c, 0 < R c)
    (hwidth : ∀ c, R c < Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2)))
    (a : Components Gamma F → ℂ) : Continuous (actualGlobalStarTrial Gamma F hs hd R a) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hc : ∃ c : F, x ∈ classCollar Gamma c.val
  · obtain ⟨c, hc⟩ := hc
    exact (actualGlobalStarTrial_continuousOn_collar Gamma F hs hd R a c (hR c)).continuousAt
      ((isOpen_lt (continuous_infDist_pt _) continuous_const).mem_nhds hc)
  · have hx : x ∈ actualStarTrialExterior Gamma F R := by
      intro c
      have hn : x ∉ classCollar Gamma c.val := fun hm => hc ⟨c, hm⟩
      exact (hwidth c).trans_le (le_of_not_gt hn)
    have hcont := (actualCoreBaseline_continuousOn Gamma F a).mono
      (actualStarTrialExterior_subset_complement Gamma F R hR)
    have heq : EqOn (actualCoreBaseline Gamma F a) (actualGlobalStarTrial Gamma F hs hd R a)
        (actualStarTrialExterior Gamma F R) := fun y hy =>
      (actualGlobalStarTrial_on_exterior Gamma F hs hd R hR a y hy).symm
    exact (hcont.congr heq.symm).continuousAt ((actualStarTrialExterior_open Gamma F R).mem_nhds hx)

end WP.V5.Stage1.FermiCollar
