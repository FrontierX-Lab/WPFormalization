import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.RelativeExterior
import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.Reparam
import Papers.WP.Proof.Topology.Annulus.CircleHomeomorphIsotopy
import Papers.WP.Proof.Critical.ShortConfigurationBoundaryCycles

/-! The exact ordinary annulus between the physical and attaching
circles gives their original unoriented free homotopy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped unitInterval

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive
open WP.Critical.ShortConfiguration WP.V5.Stage1.CollarInjectivity

private def frontierLoopParameter : C(I,LoopCircle) := ⟨Quot.mk loopCircleEndpoint,continuous_quot_mk⟩

/-- A real annulus with both original embedded boundary images gives a
free homotopy, with the sign chosen from the true circle reparametrization. -/
theorem relativePhysicalAnnulus_boundary_freeHomotopy {X : Type} [TopologicalSpace X] [T2Space X]
    (V A B : Set X) (h : RelativeBoundaryAnnulus V A B)
    (f g : ClosedLoop X) (hf : Injective f.circleMap) (hg : Injective g.circleMap)
    (hF : range f.circleMap = B) (hG : range g.circleMap = A) :
    f.UnorientedFreelyHomotopic g := by
  obtain ⟨E,_,hA,hB⟩ := h
  let m₀ : C(LoopCircle,X) := ⟨fun t => (E (t,0)).val,
    continuous_subtype_val.comp (E.continuous.comp (continuous_id.prodMk continuous_const))⟩
  let m₁ : C(LoopCircle,X) := ⟨fun t => (E (t,1)).val,
    continuous_subtype_val.comp (E.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hi₀ : Injective m₀ := fun _ _ he => congrArg Prod.fst (E.injective (Subtype.ext he))
  have hi₁ : Injective m₁ := fun _ _ he => congrArg Prod.fst (E.injective (Subtype.ext he))
  obtain ⟨a,ha⟩ := same_range_circle_reparam g.circleMap m₀ hg hi₀ (hG.trans hA.symm)
  obtain ⟨b,hb⟩ := same_range_circle_reparam f.circleMap m₁ hf hi₁ (hF.trans hB.symm)
  let q := loopCircleHomeomorphAddCircle
  let B₀ := q.symm.trans (b.trans (a.symm.trans q))
  obtain ⟨s,H,hs,_,h0,h1⟩ := circle_homeomorph_isotopy_id_or_reflection B₀
  let P (u : I × I) := (a (q.symm (H (u.1,q (frontierLoopParameter u.2)))),unitInterval.symm u.1)
  have hP : Continuous P := (a.continuous.comp (q.symm.continuous.comp (H.continuous.comp
    (continuous_fst.prodMk (q.continuous.comp (frontierLoopParameter.continuous.comp continuous_snd)))))).prodMk
    (unitInterval.continuous_symm.comp continuous_fst)
  let M : C(I × I,X) := ⟨fun p => (E (P p)).val,
    continuous_subtype_val.comp (E.continuous.comp hP)⟩
  have hM0 (t : I) : M (0,t) = f.map t := by
    change (E (a (q.symm (H (0,q (frontierLoopParameter t)))),unitInterval.symm 0)).val = _
    rw [unitInterval.symm_zero,h0]
    change m₁ (a (q.symm (q (a.symm (b (q.symm (q (frontierLoopParameter t)))))))) = _
    rw [q.symm_apply_apply,q.symm_apply_apply,a.apply_symm_apply,hb]
    rfl
  have hClosed (s : I) : M (s,0) = M (s,1) := by
    have ht : frontierLoopParameter 0 = frontierLoopParameter 1 := Quot.sound ⟨rfl,rfl⟩
    change (E (a (q.symm (H (s,q (frontierLoopParameter 0)))),unitInterval.symm s)).val =
      (E (a (q.symm (H (s,q (frontierLoopParameter 1)))),unitInterval.symm s)).val
    rw [ht]
  have hMake (g' : ClosedLoop X) (hM1 : ∀ t, M (1,t) = g'.map t) : f.FreelyHomotopic g' := by
    exact ⟨{ toFun := M
             continuous_toFun := M.continuous
             map_zero_left := hM0
             map_one_left := hM1
             prop' := hClosed }⟩
  rcases hs with hpos | hneg
  · left
    apply hMake
    intro t
    change (E (a (q.symm (H (1,q (frontierLoopParameter t)))),unitInterval.symm 1)).val = _
    rw [unitInterval.symm_one,h1,hpos,one_zsmul,q.symm_apply_apply]
    change m₀ (a (frontierLoopParameter t)) = _
    rw [ha]
    rfl
  · right
    apply hMake
    intro t
    have hSym : q (frontierLoopParameter (unitInterval.symm t)) = -q (frontierLoopParameter t) := by
      change q (Quot.mk loopCircleEndpoint (unitInterval.symm t)) = -q (Quot.mk loopCircleEndpoint t)
      change (((1 - (t : ℝ)) : ℝ) : AddCircle (1 : ℝ)) = -((t : ℝ) : AddCircle (1 : ℝ))
      rw [AddCircle.coe_sub,AddCircle.coe_period,zero_sub]
    change (E (a (q.symm (H (1,q (frontierLoopParameter t)))),unitInterval.symm 1)).val = _
    rw [unitInterval.symm_one,h1,hneg,neg_one_zsmul,←hSym,q.symm_apply_apply]
    change m₀ (a (frontierLoopParameter (unitInterval.symm t))) = _
    rw [ha]
    rfl

end WP.V5.Stage1.SupportRelativeCandidate
