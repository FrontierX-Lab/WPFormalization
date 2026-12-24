import Papers.WP.Proof.Geometry.ActualPieceCollarIncidence.ActualMeetingCollarFrontier

/-! An actual point of the original caller lying in a genuine near-cut
Fermi tube supplies the ENTIRE same lift in the caller frontier. The actual
lift and radial coordinate are retained, rather than reselected independently. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_near_cut_lift_is_boundary (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (c : Classes.Primitive Gamma) (hc : c ∈ F)
    (delta : Gamma) (b : ℝ) (hb : Classes.length Gamma c < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (x : ℍ) (hx : x ∈ pieceDomain Gamma F z)
    (hnear : |(actualCutLiftFermiChart Gamma c delta x).1| <
      physicalTrimmingRadius (Classes.length Gamma c) b + 1) :
    axisLift Gamma c delta ⊆ frontier (pieceDomain Gamma F z) := by
  let R := physicalTrimmingRadius (Classes.length Gamma c) b
  let e := actualCutLiftFermiChart Gamma c delta
  have hR : 0 < R := physicalTrimmingRadius_pos _ b (Classes.length_pos Gamma c) hb
  have hwide := physical_trimming_outer_unit_lt_standard _ b (Classes.length_pos Gamma c) hb hsmall
  have hrad : |(e x).1| < R + 1 := hnear
  have hcut (p : ClassicalTargets.Plane) (hp : |p.1| < R + 1) (hn : p.1 ≠ 0) :
      e.symm p ∈ cutOpen Gamma F := by
    rw [actualCutLiftFermiChart_symm]
    apply (cutOpen_invariant Gamma F delta _).mpr
    exact actual_class_collar_side_mem_cutOpen Gamma F hs hd c hc p (hp.trans hwide) hn
  by_cases hzero : (e x).1 = 0
  · exact cut_lift_whole_frontier Gamma F hs hd z hz c hc delta x
      ((actualCutLiftFermiChart_zero_iff Gamma c delta x).mp hzero)
      (actual_cut_axis_point_in_domain_is_frontier Gamma F z hz c hc delta x hx
        ((actualCutLiftFermiChart_zero_iff Gamma c delta x).mp hzero))
  have hxopen : x ∈ cutOpen Gamma F := by
    have h := hcut (e x) (by linarith only [hrad]) hzero
    rwa [e.symm_apply_apply] at h
  have hxcomp : x ∈ cutComponent Gamma F z := by
    rw [← pieceDomain_inter_cutOpen Gamma F z hz]
    exact ⟨hx, hxopen⟩
  have hhalf : e.symm (0, 0) ∈ pieceDomain Gamma F z := by
    rcases lt_or_gt_of_ne hzero with hn | hp
    · have hsub : e.symm '' (Ioo (-(R + 1)) 0 ×ˢ (univ : Set ℝ)) ⊆ cutOpen Gamma F := by
        rintro q ⟨p, hpr, rfl⟩
        apply hcut p
        · rw [abs_of_neg hpr.1.2]
          linarith [hpr.1.1]
        · exact hpr.1.2.ne
      have hin : x ∈ e.symm '' (Ioo (-(R + 1)) 0 ×ˢ (univ : Set ℝ)) := by
        refine ⟨e x, ⟨⟨?_, hn⟩, mem_univ _⟩, e.symm_apply_apply x⟩
        rw [abs_of_neg hn] at hrad
        linarith
      exact (actual_Fermi_band_in_caller_piece Gamma F z e (-(R + 1)) 0
        (by linarith) hsub x hin hxcomp).2
          ⟨(0, 0), ⟨⟨by linarith, le_rfl⟩, mem_univ _⟩, rfl⟩
    · have hsub : e.symm '' (Ioo 0 (R + 1) ×ˢ (univ : Set ℝ)) ⊆ cutOpen Gamma F := by
        rintro q ⟨p, hpr, rfl⟩
        apply hcut p
        · rw [abs_of_pos hpr.1.1]
          exact hpr.1.2
        · exact hpr.1.1.ne'
      have hin : x ∈ e.symm '' (Ioo 0 (R + 1) ×ˢ (univ : Set ℝ)) := by
        refine ⟨e x, ⟨⟨hp, ?_⟩, mem_univ _⟩, e.symm_apply_apply x⟩
        rw [abs_of_pos hp] at hrad
        linarith
      exact (actual_Fermi_band_in_caller_piece Gamma F z e 0 (R + 1)
        (by linarith) hsub x hin hxcomp).2
          ⟨(0, 0), ⟨⟨le_rfl, by linarith⟩, mem_univ _⟩, rfl⟩
  have haxis : e.symm (0, 0) ∈ axisLift Gamma c delta := by
    apply (actualCutLiftFermiChart_zero_iff Gamma c delta _).mp
    change (e (e.symm (0, 0))).1 = 0
    rw [e.apply_symm_apply]
  exact cut_lift_whole_frontier Gamma F hs hd z hz c hc delta _ haxis
    (actual_cut_axis_point_in_domain_is_frontier Gamma F z hz c hc delta _ hhalf haxis)

end WP.V5.Stage1.FermiCollar
