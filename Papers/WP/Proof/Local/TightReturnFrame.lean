import Papers.WP.Proof.Geometry.ActualClosestLiftIntrinsicArc
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualSameShoreCornerCarrier
import Papers.WP.Proof.Local.CutTree.WallDeckAction
import Papers.WP.Proof.Tight.JointCuspRun

/-! Orient the wall toward the same physical chamber at both ends of the arc. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut.TightReturn
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel Axial Axial.Classification WP.Geometry.HyperbolicCollar
open WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.CoherentLift

variable {Γ : SurfaceGroup} {m : ℕ} {A : Fin m → PSLAxis Γ} (c : Vertex Γ A)
local notation "C" => componentRegion Γ A c

theorem oriented (E : LiftedWall Γ A) (v : PSLAxis Γ) (hv : range v.axis = E.val)
    (x : ℍ) (hx : x ∈ C) :
    ∃ P : SL(2, ℝ), range (conjugateAxis P) = E.val ∧
      ∀ z ∈ C, (P⁻¹ • z).re < 0 := by
  obtain ⟨P,hP⟩ := exists_frame_range v.axis v.isometry
  have he := hP.symm.trans hv
  let f (z : ℍ) := (P⁻¹ • z).re
  have hf : Continuous f :=
    UpperHalfPlane.continuous_re.comp (continuous_const_smul P⁻¹)
  have hn (z) (hz : z ∈ C) : f z ≠ 0 := by
    intro h
    have hg : axis (Real.log (P⁻¹ • z).im) = P⁻¹ • z := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · exact h.symm
      change Real.exp (Real.log (P⁻¹ • z).im) = (P⁻¹ • z).im
      exact Real.exp_log (P⁻¹ • z).im_pos
    apply hz.1
    rw [preimage_downstairsCut_eq_liftedWalls]
    refine mem_iUnion.mpr ⟨E, he ▸ ?_⟩
    refine ⟨Real.log (P⁻¹ • z).im,?_⟩
    unfold conjugateAxis
    rw [hg, smul_inv_smul]
  have hc : IsPreconnected (C) := by
    obtain ⟨z,hz⟩ := ConnectedComponents.surjective_coe c
    rw [componentRegion_eq_componentIn Γ A c z hz]
    exact isPreconnected_connectedComponentIn
  have h (z) (hz : z ∈ C) :=
    FiniteCut.same_strict_sign hc f hf.continuousOn hn x z hx hz
  rcases lt_or_gt_of_ne (hn x hx) with h'|h'
  · exact ⟨P,he,fun z hz => ((h z hz).resolve_left (fun a => h'.not_gt a.1)).2⟩
  exact ⟨P * quarterTurn,(range_conjugateAxis_quarterTurn P).trans he,fun z hz =>
    (FiniteCut.actual_reversed_axis_frame_negative_side_iff P z).mpr
      ((h z hz).resolve_right (fun a => h'.not_gt a.1)).2⟩

theorem stays {d : Deck Γ} (hd : d • c = c) {z : ℍ} (hz : z ∈ C) :
    (d : PSL2) • z ∈ C := by
  have hh : componentAction Γ A d c = c := hd
  have hm := componentRegion_move Γ A d c
  rw [hh] at hm
  exact hm.symm ▸ mem_image_of_mem (fun x => (d : PSL2) • x) hz

variable (l : SL2Lift (Deck Γ))

theorem read (d : Deck Γ) (z : ℍ) :
    (l.equivalence.symm d : SL(2, ℝ)) • z = (d : PSL2) • z := by
  rw [← lift_action, l.equivalence.apply_symm_apply]

end WP.V5.GenuineChildCut.TightReturn
end
