import Papers.WP.Proof.Geometry.HyperbolicPeriodicDiskCurves
import Papers.WP.Proof.Geometry.HyperbolicAxisOrientation
import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.LiftedCrossingParity
import Papers.WP.Proof.Topology.Crosscut.UnitDiskContinuousCrossing

/-! Alternating ideal endpoints of two true deck-equivariant plane curves
force their actual lifted traces to meet. This works for arbitrary curves
produced by an original geometric marking. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000

open Set Function Filter Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicBoundary

open WP.Geometry.HyperbolicModel.Axial Classification
open WP.Topology.LineDiskCompactification
open WP.Topology.DiskCrosscut

/-- The alternating ideal ends of a pair of actual axial deck words force
an intersection of any two continuous equivariant lifted realizations.
No linearity of the original ambient marking is needed. -/
theorem original_periodic_lifts_meet_of_alternating_endpoints (A B P : SL(2,ℝ))
    (hA : 2 < |Matrix.trace A.val|) (hB : 2 < |Matrix.trace B.val|)
    (G H : C(ℝ,ℍ)) (hG : ∀ t, G (t+1) = A • G t) (hH : ∀ t, H (t+1) = B • H t)
    (hAlt : (axisCurve ((conjugator A hA)⁻¹*P*conjugator B hB) 0).im*
      (axisCurve ((conjugator A hA)⁻¹*P*conjugator B hB) 1).im < 0) :
    ∃ s t : ℝ, G s = P • H t := by
  let S := (conjugator A hA)⁻¹
  let Q := S*P*conjugator B hB
  let g := periodicDiskCurve A hA G 1
  let h := periodicDiskCurve B hB H Q
  have hgbot : Tendsto g atBot (𝓝 (-1 : ℂ)) := by
    simpa only [g,axisCurve_identity,show ((0 : unitInterval) : ℝ) = 0 from rfl,
      mul_zero,Complex.ofReal_zero,zero_sub] using periodicDiskCurve_atBot A hA G 1 hG
  have hgtop : Tendsto g atTop (𝓝 (1 : ℂ)) := by
    have h' := periodicDiskCurve_atTop A hA G 1 hG
    norm_num [axisCurve_identity] at h'
    exact h'
  let L := axisCurve Q 0
  let R := axisCurve Q 1
  have hbot : Tendsto h atBot (𝓝 L) := periodicDiskCurve_atBot B hB H Q hH
  have htop : Tendsto h atTop (𝓝 R) := periodicDiskCurve_atTop B hB H Q hH
  let a := intervalCurve g hgbot hgtop
  let b := intervalCurveBetween h L R hbot htop
  have ha (t : unitInterval) (ht : t ∈ Ioo 0 1) : ‖a t‖ < 1 :=
    (intervalCurve_norm_lt_iff g hgbot hgtop (periodicDiskCurve_norm_lt_one A hA G 1) t).mpr ht
  have hb (t : unitInterval) (ht : t ∈ Ioo 0 1) : ‖b t‖ < 1 := by
    change ‖intervalCurveBetween h L R hbot htop t‖ < 1
    rw [intervalCurveBetween_on_interior h L R hbot htop t ht]
    exact periodicDiskCurve_norm_lt_one B hB H Q _
  have hL : ‖b 0‖ = 1 := by
    simp only [b,intervalCurveBetween_zero]
    exact axisCurve_norm_eq_one_of_endpoint Q 0 (Or.inl rfl)
  have hR : ‖b 1‖ = 1 := by
    simp only [b,intervalCurveBetween_one]
    exact axisCurve_norm_eq_one_of_endpoint Q 1 (Or.inr rfl)
  obtain ⟨s,hs,t,ht,he⟩ := unitDisk_continuous_crossing a b (by simp [a]) (by simp [a]) ha hb hL hR
    (by simpa only [b,intervalCurveBetween_zero,intervalCurveBetween_one] using hAlt)
  obtain ⟨s',hS⟩ : a s ∈ range g := intervalCurve_interior_image g hgbot hgtop ▸ mem_image_of_mem a hs
  obtain ⟨t',hT⟩ : b t ∈ range h := intervalCurveBetween_interior_image h L R hbot htop ▸ mem_image_of_mem b ht
  refine ⟨s',t',?_⟩
  have hG' : g s' = cayley (S • G s') := by simp [g,periodicDiskCurve,normalizedCurve,S]
  have hH' : h t' = cayley (S • (P • H t')) := by
    change periodicDiskCurve B hB H (S*P*conjugator B hB) t' = _
    rw [periodicDiskCurve_change_frame B hB H (S*P),mul_smul]
  have hE : cayley (S • G s') = cayley (S • (P • H t')) :=
    hG'.symm.trans (hS.trans (he.trans (hT.symm.trans hH')))
  exact (isometry_smul ℍ S).injective (cayleyHomeomorph.injective (Subtype.ext hE))

/-- Distinct complete axes of actually disjoint equivariant curves are
disjoint. It suffices to compare their actual Cayley endpoints. -/
theorem original_periodic_disjoint_straightened_axes (A B P : SL(2,ℝ))
    (hA : 2 < |Matrix.trace A.val|) (hB : 2 < |Matrix.trace B.val|)
    (G H : C(ℝ,ℍ)) (hG : ∀ t, G (t+1) = A • G t) (hH : ∀ t, H (t+1) = B • H t)
    (hDisj : Disjoint (range G) ((fun z : ℍ => P • z) '' range H))
    (hDistinct : range (hyperbolicAxis A hA) ≠ (fun z : ℍ => P • z) '' range (hyperbolicAxis B hB)) :
    Disjoint (range (hyperbolicAxis A hA)) ((fun z : ℍ => P • z) '' range (hyperbolicAxis B hB)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ ⟨_,⟨t,rfl⟩,hMeet⟩
  let Q := (conjugator A hA)⁻¹*P*conjugator B hB
  have hNorm : axis s = Q • axis t := by
    have h := congrArg ((conjugator A hA)⁻¹ • ·) hMeet
    simpa only [hyperbolicAxis,conjugateAxis,Q,mul_smul,inv_smul_smul] using h.symm
  obtain ⟨v,hv,hparam⟩ := exists_verticalParameter t
  have hIm : (axisCurve Q v).im = 0 := by
    rw [axisCurve_eq_cayley Q v hv,hparam,← hNorm]
    exact cayley_axis_im_zero s
  rcases alternate_or_diameter_of_axisCurve_im_zero Q v hv hIm with hAlt | hLine
  · obtain ⟨w,p,hw⟩ := original_periodic_lifts_meet_of_alternating_endpoints A B P hA hB G H hG hH hAlt
    exact Set.disjoint_left.mp hDisj (mem_range_self w) ⟨H p,mem_range_self p,hw.symm⟩
  · apply hDistinct
    obtain ⟨r,hr | hr⟩ := exists_shift_or_reverse_of_diameter Q hLine
    · ext x
      constructor
      · rintro ⟨w,rfl⟩
        refine ⟨hyperbolicAxis B hB (w-r),mem_range_self _,?_⟩
        have h := congrArg (conjugator A hA • ·) (hr (w-r))
        rw [sub_add_cancel] at h
        simpa only [Q,hyperbolicAxis,conjugateAxis,mul_smul,smul_inv_smul] using h
      · rintro ⟨_,⟨w,rfl⟩,rfl⟩
        refine ⟨w+r,?_⟩
        have h := congrArg (conjugator A hA • ·) (hr w)
        simpa only [Q,hyperbolicAxis,conjugateAxis,mul_smul,smul_inv_smul] using h.symm
    · ext x
      constructor
      · rintro ⟨w,rfl⟩
        refine ⟨hyperbolicAxis B hB (r-w),mem_range_self _,?_⟩
        have h := congrArg (conjugator A hA • ·) (hr (r-w))
        rw [show -(r-w)+r = w by ring] at h
        simpa only [Q,hyperbolicAxis,conjugateAxis,mul_smul,smul_inv_smul] using h
      · rintro ⟨_,⟨w,rfl⟩,rfl⟩
        refine ⟨-w+r,?_⟩
        have h := congrArg (conjugator A hA • ·) (hr w)
        simpa only [Q,hyperbolicAxis,conjugateAxis,mul_smul,smul_inv_smul] using h.symm

end WP.Geometry.HyperbolicBoundary
