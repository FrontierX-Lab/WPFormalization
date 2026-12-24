import Papers.WP.Proof.Local.GenuineCutModuli.ActualCuffOrientation
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeReferenceCuffSides

/-! A based oriented marking has the same two literal signs on the
original primitive geodesic and its adjacent sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel.Axial

/-- For the same selected real lift of a marked cuff, preserving its
primitive orientation preserves the two actual named adjacent regions.
Reversing that primitive exchanges those regions. -/
theorem original_oriented_marking_cuff_side_sign
    (R : SurfaceGroup) (a b : PSLAxis R) (D : CutSides a) (E : CutSides b)
    (hb : InjOn (projection R ∘ b.axis) (Ico 0 b.period))
    (F : ℍ ≃ₜ ℍ) (e : MulAut (Deck R)) (hIso : IsotopicToIdentity F)
    (hEquiv : ∀ (g : Deck R) (z : ℍ), F ((g : PSL2) • z) = (e g : PSL2) • F z)
    (hAxis : F '' axisWall a = axisWall b)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hDeck : e a.deck = b.deck^s) :
    F '' componentRegion a D.left = componentRegion b (if s = 1 then E.left else E.right) ∧
    F '' componentRegion a D.right = componentRegion b (if s = 1 then E.right else E.left) := by
  let θ (t : ℝ) := Real.log ((E.normalization⁻¹ : SL(2,ℝ)) • F (a.axis t)).im
  have hLog (t : ℝ) :
      Real.log ((E.normalization⁻¹ : SL(2,ℝ)) • b.axis t).im = t := by
    rw [E.normalizedAxis,inv_smul_smul]
    simp [WP.Geometry.HyperbolicModel.Axial.axis,Real.log_exp]
  have hParam (t : ℝ) : F (a.axis t) = b.axis (θ t) := by
    have h : F (a.axis t) ∈ axisWall b := hAxis ▸ mem_image_of_mem F (mem_range_self t)
    obtain ⟨u,hu⟩ := h
    have hθ : θ t = u := by
      change Real.log ((E.normalization⁻¹ : SL(2,ℝ)) • F (a.axis t)).im = _
      rw [←hu,hLog]
    rwa [hθ,eq_comm]
  have hθI : Injective θ := fun _ _ h =>
    a.isometry.injective (F.injective ((hParam _).trans (h ▸ (hParam _).symm)))
  have hθS : Surjective θ := by
    intro t
    obtain ⟨x,⟨u,hu⟩,hx⟩ : b.axis t ∈ F '' axisWall a := hAxis.symm ▸ mem_range_self t
    exact ⟨u,b.isometry.injective ((hParam u).symm.trans (congrArg F hu |>.trans hx))⟩
  have hCont : Continuous θ := (UpperHalfPlane.continuous_im.comp
    ((isometry_smul ℍ (E.normalization⁻¹ : SL(2,ℝ))).continuous.comp
      (F.continuous.comp a.isometry.continuous))).log (fun z => (F (a.axis z) |> (E.normalization⁻¹ • ·)).im_ne_zero)
  have hPower (t : ℝ) : ((b.deck^s : Deck R) : PSL2) • b.axis t =
      b.axis (t + (s : ℝ)*b.period) := by
    rcases hs with h | h
    · simpa only [h,zpow_one,Int.cast_one,one_mul] using b.translates t
    · rw [h,zpow_neg_one,Subgroup.coe_inv,Int.cast_neg,Int.cast_one,neg_one_mul]
      have hb := b.translates (t-b.period)
      rw [sub_add_cancel] at hb
      rw [←sub_eq_add_neg,←hb,inv_smul_smul]
  have hPeriod : θ a.period = θ 0 + (s : ℝ)*b.period := by
    apply b.isometry.injective
    rw [←hParam,←show (a.deck : PSL2) • a.axis 0 = a.axis a.period by
      simpa only [zero_add] using a.translates 0,hEquiv,hDeck,hParam,hPower]
  have hMonotone : ((s : ℝ) = 1 ∧ StrictMono θ) ∨ ((s : ℝ) = -1 ∧ StrictAnti θ) := by
    have hMono := hCont.strictMono_of_inj hθI
    rcases hs with h | h
    · have hLt : θ 0 < θ a.period := by rw [hPeriod,h,Int.cast_one,one_mul]; linarith [b.period_pos]
      exact Or.inl ⟨by simp [h],hMono.resolve_right (fun g => hLt.not_gt (g a.period_pos))⟩
    · have hLt : θ a.period < θ 0 := by
        rw [hPeriod,h,Int.cast_neg,Int.cast_one,neg_one_mul]
        linarith [b.period_pos]
      exact Or.inr ⟨by simp [h],hMono.resolve_left (fun g => hLt.not_gt (g a.period_pos))⟩
  have hBoth := actual_normalized_cuff_side_regions_transport R a b D E hb F e hEquiv hAxis
  have hSign := original_plane_cuff_axis_direction_controls_side D.normalization E.normalization
    F hIso (s : ℝ) θ hθS hMonotone (fun t => by
      rw [←D.normalizedAxis,←E.normalizedAxis,hParam])
  obtain ⟨z,hZ⟩ := ConnectedComponents.surjective_coe D.left
  have hZmem : z.val ∈ componentRegion a D.left := ⟨z,hZ,rfl⟩
  have hNeg : ((D.normalization⁻¹ : SL(2,ℝ)) • z.val).re < 0 := by
    obtain ⟨u,hu,hU⟩ := D.leftSide hZmem
    rw [←hU,inv_smul_smul]
    exact hu
  have hTargetLeft (h : F '' componentRegion a D.left = componentRegion b E.left) :
      ((E.normalization⁻¹ : SL(2,ℝ)) • F z.val).re < 0 := by
    obtain ⟨u,hu,hU⟩ := E.leftSide (h ▸ mem_image_of_mem F hZmem)
    rw [←hU,inv_smul_smul]
    exact hu
  have hTargetRight (h : F '' componentRegion a D.left = componentRegion b E.right) :
      0 < ((E.normalization⁻¹ : SL(2,ℝ)) • F z.val).re := by
    obtain ⟨u,hu,hU⟩ := E.rightSide (h ▸ mem_image_of_mem F hZmem)
    rw [←hU,inv_smul_smul]
    exact hu
  have hPositive := hSign z.val hNeg.ne
  rcases hs with h | h
  · rw [h,Int.cast_one,one_mul] at hPositive
    have hImpossible (hx : F '' componentRegion a D.left = componentRegion b E.right) : False :=
      (mul_neg_of_neg_of_pos hNeg (hTargetRight hx)).not_gt hPositive
    simpa only [h,ite_true] using hBoth.resolve_right (fun hh => hImpossible hh.1)
  · have hn : s ≠ 1 := by rw [h]; decide
    rw [h,Int.cast_neg,Int.cast_one,neg_one_mul] at hPositive
    have hImpossible (hx : F '' componentRegion a D.left = componentRegion b E.left) : False :=
      (mul_neg_of_pos_of_neg (neg_pos.mpr hNeg) (hTargetLeft hx)).not_gt hPositive
    simpa only [ite_eq_right hn] using hBoth.resolve_left (fun hh => hImpossible hh.1)

#print axioms original_oriented_marking_cuff_side_sign

end WP.V5.BoundaryRelabelProposal
