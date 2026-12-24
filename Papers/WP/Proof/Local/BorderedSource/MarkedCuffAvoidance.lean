import Papers.WP.Proof.Local.BorderedSource.ReferenceNonperipheralAxes
import Papers.WP.Proof.Local.CutTree.WallDeckAction
import Papers.WP.Proof.Local.FullWordCut.AxisSets
import Papers.WP.Proof.Geometry.ActualCoreBoundary.Wall
import Papers.WP.Proof.Geometry.HyperbolicCoincidentPrimitiveClasses

/-! A genuinely nonperipheral marked geodesic avoids the original
physical cuff. Meeting the closed convex core's boundary line would
force the very same deck wall and a peripheral reference word. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreCover
open WP.V5.Local.CuspLabels (parabolic_not_axial isAxial_conjugate isAxial_inv)
open WP.V5.Local.FullWordCut (axisSet_conjugate)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.FreeLoops (eq_or_inv_of_primitive_zpow)
open WP.Geometry.HyperbolicModel.ConvexDomain (BoundaryWall)
open WP.V5.Stage1.CoreBoundary (geodesic_eq_wall_of_meet)

private theorem axial_set_has_normalized_frame (x : PSL2) (hx : IsAxial x) :
    ∃ A : SL(2,ℝ), axisSet x = range (conjugateAxis A) := by
  obtain ⟨M,rfl⟩ := QuotientGroup.mk_surjective x
  have hM := (isAxial_mk_iff M).mp hx
  exact ⟨conjugator M hM,axisSet_eq_range _ _ (isometry_hyperbolicAxis M hM) _
    (translationLength_pos M hM) (hyperbolicAxis_translates M hM)⟩

/-- The full inherited positive cuff lies in the actual complement of
the marked straightened cut. No previous interior hypothesis about the
new geodesic is needed. -/
theorem marked_reference_cut_avoids_positive_cuff
    {R : CofiniteSurfaceGroup} {k : ℕ} {P : PeripheralSystem R.val k} {L : Fin k → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P L)
    (a : PSLAxis R.val) (b : PSLAxis (BorderedWP.markedImage ρ))
    (hWord : b.deck = markedReferenceDeckEquiv ρ a.deck) (i : Fin k) (hL : 0 < L i) :
    axisSet (markedReferenceDeckEquiv ρ (P.generator i) : PSL2) ⊆
      cutOpen (BorderedWP.markedImage ρ) (fun _ : Fin 1 => b) := by
  let Γ := BorderedWP.markedImage ρ
  let e := markedReferenceDeckEquiv ρ
  let q := e (P.generator i)
  let cut : Fin 1 → PSLAxis Γ := fun _ => b
  let C := coreDomain Γ.val.group
  have hFront : axisSet (q : PSL2) ⊆ frontier C := ρ.property.boundary_frontier i hL
  have hQ : IsAxial (q : PSL2) := ρ.property.boundary_axial i hL
  have hB : IsAxial (b.deck : PSL2) := ⟨b.axis,b.isometry,b.period,b.period_pos,b.translates⟩
  have hA : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  obtain ⟨o,ho⟩ := ρ.property.core_interior_nonempty
  obtain ⟨N,hN⟩ := axial_set_has_normalized_frame q hQ
  let Q : BoundaryWall C := ⟨axisSet (q : PSL2),N,hN.symm,hFront⟩
  intro z hz
  change projection Γ z ∉ downstairsCut Γ cut
  intro hCut
  change projection Γ z ∈ ⋃ _ : Fin 1, pslAxisTrace Γ b at hCut
  obtain ⟨_,_,⟨t,rfl⟩,ht⟩ := mem_iUnion.mp hCut
  obtain ⟨d,hd⟩ := (projection_eq_iff Γ _ _).mp ht
  let w := d * b.deck * d⁻¹
  have hW : IsAxial (w : PSL2) := isAxial_conjugate hB (d : PSL2)
  have hLift : axisSet (w : PSL2) = (fun z : ℍ => (d : PSL2) • z) '' range b.axis := by
    change axisSet ((d : PSL2) * (b.deck : PSL2) * (d : PSL2)⁻¹) = _
    rw [axisSet_conjugate,axisSet_eq_range _ _ b.isometry _ b.period_pos b.translates]
  have hzW : z ∈ axisSet (w : PSL2) := by
    rw [hLift]
    exact ⟨b.axis t,mem_range_self t,hd⟩
  obtain ⟨M,hM⟩ := axial_set_has_normalized_frame w hW
  obtain ⟨s,hs⟩ : z ∈ range (conjugateAxis M) := hM ▸ hzW
  have hCore : range (conjugateAxis M) ⊆ C :=
    hM ▸ axisSet_subset_core Γ.val.group (w : PSL2) w.property hW
  have hEq : axisSet (w : PSL2) = axisSet (q : PSL2) :=
    hM.trans (geodesic_eq_wall_of_meet C (coreDomain_convex _) o ho Q M hCore s (hs.symm ▸ hz))
  let W : LiftedWall Γ cut := ⟨axisSet (w : PSL2),0,d,hLift⟩
  have hFix : q ∈ wallStabilizer Γ cut W := by
    apply (mem_wallStabilizer_iff_move Γ cut W q).mpr
    apply Subtype.ext
    change (fun z : ℍ => (q : PSL2) • z) '' axisSet (w : PSL2) = axisSet (w : PSL2)
    rw [hEq,←axisSet_conjugate]
    simp only [mul_inv_cancel_right]
  rw [wallStabilizer_eq_primitive_zpowers Γ cut W 0 d hLift] at hFix
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp hFix
  have hP : ∀ c : Deck Γ, ∀ n : ℕ, 2 ≤ n → c^n ≠ q := by
    intro c n hn he
    apply (P.primitive i).2 (e.symm c) n hn
    simpa only [map_pow,MulEquiv.symm_apply_apply,q] using congrArg e.symm he
  have hBack : e.symm w = e.symm d * a.deck * (e.symm d)⁻¹ := by
    change e.symm (d * b.deck * d⁻¹) = _
    rw [hWord]
    simp only [map_mul,map_inv]
    rw [show e.symm (markedReferenceDeckEquiv ρ a.deck) = a.deck from e.symm_apply_apply _]
  have hBackAx : IsAxial (e.symm w : PSL2) := by
    rw [hBack,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv]
    exact isAxial_conjugate hA _
  have hContr : IsAxial (P.generator i : PSL2) := by
    obtain he | he := eq_or_inv_of_primitive_zpow w q hP m hm.symm
    · have he' : P.generator i = e.symm w := by
        simpa only [q,MulEquiv.symm_apply_apply] using congrArg e.symm he
      exact he'.symm ▸ hBackAx
    · have he' : P.generator i = (e.symm w)⁻¹ := by
        simpa only [q,MulEquiv.symm_apply_apply,map_inv] using congrArg e.symm he
      rw [he',Subgroup.coe_inv]
      exact isAxial_inv hBackAx
  exact (parabolic_not_axial (P.parabolic i)) hContr

end WP.V5.Local.BorderedSource
