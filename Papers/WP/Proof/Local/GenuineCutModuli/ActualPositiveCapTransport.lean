import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveCapIncidence
import Papers.WP.Proof.Local.BorderedSource.MarkedReferenceStraightening
import Papers.WP.Proof.Local.BorderedSource.ReferenceRootCuff
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! The retained simple curve has its actual reference partition on the positive cap. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CuspLabels WP.V5.Local.BorderedSource WP.V5.Local.FN
open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift
open WP.V5.Spectral (carrierBoundaryLengths)
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry

variable {R : CofiniteSurfaceGroup} {k : ℕ} (P : PeripheralSystem R.val (k + 1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {L : Fin 1 → ℝ} (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L))
  (a : PSLAxis R.val)
local notation "Γ" => BorderedWP.markedImage ρ
local notation "e" => markedReferenceDeckEquiv ρ
local notation "A" => fun _ : Fin 1 => a
local notation "q" => P.generator (Fin.last k)
local notation "B" b:max => fun _ : Fin 1 => b

include l in
theorem exists_marked_axis_on_positive_face
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period)) :
    ∃ b : PSLAxis Γ, b.deck = (e) a.deck ∧
      InjOn (projection Γ ∘ b.axis) (Ico 0 b.period) := by
  let F : C(unitInterval,ℍ) := ⟨fun t => a.axis (t.val * a.period),
    a.isometry.continuous.comp (continuous_subtype_val.mul continuous_const)⟩
  have hEnd : F 1 = (a.deck : PSL2) • F 0 := by
    change a.axis (1*a.period) = (a.deck : PSL2) • a.axis (0*a.period)
    rw [one_mul,zero_mul,←zero_add a.period,←a.translates]
  let f : ClosedLoop (OrbitSurface R.val) := {
    map := ⟨projection R.val ∘ F, (continuous_projection R.val).comp F.continuous⟩
    closed := by
      change projection R.val (F 0) = projection R.val (F 1)
      rw [hEnd]
      exact (projection_smul R.val a.deck (F 0)).symm }
  have hs : f.Simple := by
    intro s hS t hT hEq
    have hMem {u : unitInterval} (h : u ∈ Ico (0 : unitInterval) 1) :
        u.val * a.period ∈ Ico (0 : ℝ) a.period := by
      refine ⟨mul_nonneg u.property.1 a.period_pos.le,?_⟩
      simpa only [one_mul] using
        (mul_lt_mul_of_pos_right (show u.val < 1 from h.2) a.period_pos)
    have hVals := ha (hMem hS) (hMem hT) hEq
    exact Subtype.ext (mul_right_cancel₀ a.period_pos.ne' hVals)
  let l' := classicalLift (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l'.group := classicalLift_discrete (Deck Γ) (Γ).property.2
  let _ : IsCancelSMul l'.group ℍ := classicalLift_free (Deck Γ) (Γ).property.2
  obtain ⟨_,_,b,_,hb,_,hsb,_⟩ :=
    actual_marked_axis_of_original_reference_loop ρ l l' a f hs F rfl hEnd
  exact ⟨b,hb,hsb⟩

set_option maxHeartbeats 1600000 in
-- The two actual component actions are transported through the marked deck equivalence.
theorem exists_actual_marked_cap_shores (hL : ∀ i, 0 < L i)
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (b : PSLAxis Γ) (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period))
    (hDeck : b.deck = (e) a.deck)
    (I : Finset (Fin (k + 1))) (hI : Fin.last k ∉ I)
    (w : DownstairsVertex R.val A ≃ Fin 2)
    (hw : ∀ i, w (downstairsComponent R.val A (cuspVertex R.val A P i)) =
      if i ∈ I then 0 else 1) :
    ∃ (v : Vertex Γ (B b)) (r : CutPoint Γ (B b)),
      r.val ∈ axisSet ((e) q : PSL2) ∧
      downstairsComponent Γ (B b) v ≠ downstairsComponent Γ (B b) (ConnectedComponents.mk r) ∧
      ∀ i : Fin k, i.castSucc ∈ I ↔
        downstairsComponent Γ (B b) (cuspVertex Γ (B b) (markedCuspPeripherals hL ρ) i) =
          downstairsComponent Γ (B b) v := by
  classical
  have hA : IsSimpleCut R.val A :=
    ⟨fun _ => ha,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  have hB : IsSimpleCut Γ (B b) :=
    ⟨fun _ => hb,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨F,hF,hAct⟩ := ρ.property.marking
  obtain ⟨E,hE,_⟩ := exists_original_transported_chamber_equiv R.val Γ A (B b) hA hB
    0 (e) (fun _ => hDeck) R.property.2 F hF hAct
  let j := originalTransportedDownstairsEquiv R.val Γ A (B b) hA hB (e) E hE
  let u := j.symm.trans w
  have hFix (i : Fin (k + 1)) :
      (e) (P.generator i) ∈ CutTree.componentStabilizer Γ (B b) (E (cuspVertex R.val A P i)) := by
    have hc : componentAction R.val A (P.generator i) (cuspVertex R.val A P i) =
        cuspVertex R.val A P i := cuspVertex_fixed R.val A P i
    exact (hE _ _).symm.trans (congrArg E hc)
  have hu (i : Fin (k + 1)) :
      u (downstairsComponent Γ (B b) (E (cuspVertex R.val A P i))) =
        if i ∈ I then 0 else 1 := by
    rw [←originalTransportedDownstairsEquiv_apply R.val Γ A (B b) hA hB (e) E hE]
    exact (congrArg w (j.symm_apply_apply _)).trans (hw i)
  obtain ⟨v,hv⟩ := downstairsComponent_surjective Γ (B b) (u.symm 0)
  have hv0 : u (downstairsComponent Γ (B b) v) = 0 := by
    rw [hv,u.apply_symm_apply]
  have hLength : 0 < carrierBoundaryLengths k L (Fin.last k) := by
    have he : Fin.last k = Fin.natAdd k (0 : Fin 1) := by apply Fin.ext; simp
    rw [he,carrierBoundaryLengths,Fin.append_right]
    exact hL _
  have hPrim : IsPrimitiveDeck Γ ((e) q) := by
    have hOrig : IsPrimitiveDeck R.val q := P.primitive (Fin.last k)
    refine ⟨fun h => hOrig.1 ((e).injective (h.trans (e).map_one.symm)),?_⟩
    intro w m hm he
    apply hOrig.2 ((e).symm w) m hm
    simpa only [map_pow,MulEquiv.symm_apply_apply] using congrArg (e).symm he
  have hAx : IsAxial ((e) q : PSL2) := ρ.property.boundary_axial _ hLength
  have hAvoid := marked_reference_cut_avoids_positive_cuff ρ a b hDeck (Fin.last k) hLength
  obtain ⟨x,hx⟩ : (axisSet ((e) q : PSL2)).Nonempty := by
    obtain ⟨g,hg,t,ht,htr⟩ := hAx
    rw [axisSet_eq_range _ g hg t ht htr]
    exact range_nonempty _
  refine ⟨v,⟨x,hAvoid hx⟩,hx,?_,?_⟩
  · have hShore := (axial_shore_iff_conjugate_stabilizer Γ (B b) hB ((e) q) hPrim hAx
      hAvoid x hx (E (cuspVertex R.val A P (Fin.last k)))).mpr
        ⟨1,by simpa only [one_mul,inv_one,mul_one] using hFix (Fin.last k)⟩
    intro he
    have h01 := hv0.symm.trans ((congrArg u (he.trans hShore)).trans (hu (Fin.last k)))
    rw [ite_eq_right hI] at h01
    exact zero_ne_one h01
  · intro i
    let P₀ := markedCuspPeripherals hL ρ
    have he : P₀.generator i = (e) (P.generator i.castSucc) := rfl
    have hc := nonaxialVertex_eq_of_fixed Γ (B b) hB (P₀.generator i) (P₀.primitive i)
      (parabolic_not_axial (P₀.parabolic i)) (E (cuspVertex R.val A P i.castSucc))
      (he.symm ▸ hFix i.castSucc)
    change _ ↔ downstairsComponent Γ (B b) (cuspVertex Γ (B b) P₀ i) = _
    rw [cuspVertex,hc,←u.injective.eq_iff,hu,hv0]
    simp

end WP.V5.GenuineChildCut
