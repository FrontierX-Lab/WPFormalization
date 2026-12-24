import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTransportedTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCommonCuffTraceMeasure

/-! A marked geometric comparison of two actual pants cuts transports
the full original mixed FN chart, including its existence and twists. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.CoreMarking (physicalLength_inv)

/-- Reindex the exact physical FN length and twist coordinates. -/
def reindexOriginalFNCoordinates {g n : ℕ} (e : Equiv.Perm (Fin (pantsDimension g n))) :
    PositiveFNDomain g n ≃ₜ PositiveFNDomain g n where
  toFun p := ⟨(p.val.1 ∘ e,p.val.2 ∘ e),fun i => p.property (e i)⟩
  invFun p := ⟨(p.val.1 ∘ e.symm,p.val.2 ∘ e.symm),fun i => p.property (e.symm i)⟩
  left_inv p := Subtype.ext (Prod.ext (funext fun i => by simp [Function.comp_apply])
    (funext fun i => by simp [Function.comp_apply]))
  right_inv p := Subtype.ext (Prod.ext (funext fun i => by simp [Function.comp_apply])
    (funext fun i => by simp [Function.comp_apply]))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_pi fun i => (continuous_apply (e i)).comp
      continuous_subtype_val.fst).prodMk
      (continuous_pi fun i => (continuous_apply (e i)).comp continuous_subtype_val.snd)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_pi fun i => (continuous_apply (e.symm i)).comp
      continuous_subtype_val.fst).prodMk
      (continuous_pi fun i => (continuous_apply (e.symm i)).comp continuous_subtype_val.snd)

private theorem same_actual_marked_holonomy
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (rho tau : BorderedWP.MarkedRepresentation P L) (h : ∀ b, rho.val.hom b = tau.val.hom b) :
    rho = tau := by
  obtain ⟨⟨r⟩,hr⟩ := rho
  obtain ⟨⟨s⟩,hs⟩ := tau
  obtain rfl := MonoidHom.ext h
  rfl

/-- Rebase the same oriented relative marking at the one original
matched cuff without changing any of its output marked classes. -/
theorem original_marked_comparison_rebase_at_cuff
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {σ : Equiv.Perm (Fin n)}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : PSLAxis R.val)
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection R.val ∘ b.axis) (Ico 0 b.period))
    (r : PeripheralRelabelling P σ)
    (hTrace : (projection R.val ∘ r.lift) '' axisWall a = curveTrace b) :
    ∃ (r' : PeripheralRelabelling P σ) (s : ℤ), (s = 1 ∨ s = -1) ∧
      r'.deck a.deck = b.deck^s ∧ r'.lift '' axisWall a = axisWall b ∧
      ∀ L, r'.markedHomeomorph P L = r.markedHomeomorph P L := by
  obtain ⟨d,s,hs,hDeck,hWall⟩ := original_marked_cuff_wall_transport_of_trace
    R.val l a b ha hb r.lift r.deck r.lift_equivariant hTrace
  let r' := r.atDeckLift d
  have hWord : r'.deck a.deck = b.deck^s := by
    simp only [r',PeripheralRelabelling.atDeckLift,MulEquiv.trans_apply,MulAut.conj_apply,inv_inv,hDeck]
    group
  have hAxis : r'.lift '' axisWall a = axisWall b := by
    change (fun z => (d : PSL2)⁻¹ • r.lift z) '' axisWall a = _
    rw [←image_image,hWall,image_image]
    simp only [inv_smul_smul,image_id']
  exact ⟨r',s,hs,hWord,hAxis,r.atDeckLift_markedHomeomorph d⟩

/-- The original reference chart transports to the full mixed slice
of the other actual pants cut, with exact physical cuff coordinates. -/
theorem original_bordered_chart_of_marked_common_cuff_traces
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D E : ReferencePants R P g} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (r : PeripheralRelabelling P σ) (e : Equiv.Perm (Fin (pantsDimension g n)))
    (hTrace : ∀ j, (projection R.val ∘ r.lift) '' axisWall (E.axis j) = curveTrace (D.axis (e j))) :
    ∃ C₁ : BorderedWP.ClassicalFNCoordinates E (L ∘ σ),
      C₁.chart = ((r.markedHomeomorph P L).symm.trans C₀.chart).trans
        (reindexOriginalFNCoordinates e) := by
  classical
  choose f s hs hDeck hWall hMarked using fun j =>
    original_marked_comparison_rebase_at_cuff l (E.axis j) (D.axis (e j))
      (E.simple j) (D.simple (e j)) r (hTrace j)
  let A := reindexOriginalFNCoordinates e
  let chart := ((r.markedHomeomorph P L).symm.trans C₀.chart).trans A
  have hMove (j : Fin (pantsDimension g n)) (rho : BorderedWP.MarkedRepresentation P L) :
      chart (BorderedWP.toMarkedClass ((f j).move P L rho)) =
        A (C₀.chart (BorderedWP.toMarkedClass rho)) := by
    change A (C₀.chart ((r.markedHomeomorph P L).symm
      ((f j).markedHomeomorph P L (BorderedWP.toMarkedClass rho)))) = _
    rw [hMarked j L,(r.markedHomeomorph P L).symm_apply_apply]
  let v (j : Fin (pantsDimension g n)) (rho : BorderedWP.MarkedRepresentation P (L ∘ σ)) :=
    (f j).backMove P L rho
  have hBack (j : Fin (pantsDimension g n)) (rho : BorderedWP.MarkedRepresentation P (L ∘ σ)) :
      (f j).move P L (v j rho) = rho := by
    apply same_actual_marked_holonomy
    intro b
    change rho.val.hom ((f j).deck.symm ((f j).deck b)) = rho.val.hom b
    rw [(f j).deck.symm_apply_apply]
  have hTwist (rho : BorderedWP.MarkedRepresentation P (L ∘ σ))
      (j : Fin (pantsDimension g n)) (t : ℝ) :
      ∃ eta : BorderedWP.MarkedRepresentation P (L ∘ σ),
        BorderedWP.PhysicalTwistRelation E j rho eta t ∧
        chart (BorderedWP.toMarkedClass eta) = borderedFNTwistCoordinate j
          (chart (BorderedWP.toMarkedClass rho)) t := by
    obtain ⟨tau,hTau,_⟩ := C₀.physicalTwists (v j rho) (e j) t
    obtain ⟨eta,hClass,hEta⟩ := original_bordered_transport_actual_physical_twist (f j) (e j) j
      (hWall j) (s j) (hs j) (hDeck j) (v j rho) tau t hTau
    rw [hBack] at hEta
    refine ⟨eta,hEta,?_⟩
    have hOld : C₀.chart (BorderedWP.toMarkedClass tau) =
        borderedFNTwistCoordinate (e j) (C₀.chart (BorderedWP.toMarkedClass (v j rho))) t :=
      Subtype.ext (C₀.actualTwist _ _ _ _ hTau)
    have hNew : chart (BorderedWP.toMarkedClass rho) =
        A (C₀.chart (BorderedWP.toMarkedClass (v j rho))) := by
      have h := hMove j (v j rho)
      rw [hBack] at h
      exact h
    rw [hClass,hMove,hOld,hNew]
    apply Subtype.ext
    let p := C₀.chart (BorderedWP.toMarkedClass (v j rho))
    change (p.val.1 ∘ e,fun k => p.val.2 (e k) + (if e k = e j then t else 0)) =
      (p.val.1 ∘ e,fun k => p.val.2 (e k) + (if k = j then t else 0))
    refine Prod.ext (by rfl) ?_
    funext k
    change p.val.2 (e k) + (if e k = e j then t else 0) = p.val.2 (e k) + (if k = j then t else 0)
    simp only [e.injective.eq_iff]
  let C₁ : BorderedWP.ClassicalFNCoordinates E (L ∘ σ) :=
    { physicalTwists := fun rho j t => by
        obtain ⟨eta,hEta,_⟩ := hTwist rho j t
        exact ⟨eta,hEta,fun tau ht => original_bordered_physical_twist_unique j rho tau eta t ht hEta⟩
      chart := chart
      actualLength := fun rho j => by
        have h := hMove j (v j rho)
        rw [hBack] at h
        rw [h]
        change (C₀.chart (BorderedWP.toMarkedClass (v j rho))).val.1 (e j) =
          physicalLength (rho.val.hom (E.axis j).deck)
        rw [C₀.actualLength]
        have hD : rho.val.hom (E.axis j).deck =
            (v j rho).val.hom ((D.axis (e j)).deck^(s j)) := by
          calc
            _ = ((f j).move P L (v j rho)).val.hom (E.axis j).deck :=
              congrArg (fun p : BorderedWP.MarkedRepresentation P (L ∘ σ) =>
                p.val.hom (E.axis j).deck) (hBack j rho).symm
            _ = (v j rho).val.hom ((f j).deck (E.axis j).deck) := rfl
            _ = _ := congrArg (v j rho).val.hom (hDeck j)
        rw [hD]
        rcases hs j with hj | hj
        · rw [hj,zpow_one]
        · rw [hj,zpow_neg_one,map_inv,physicalLength_inv]
      actualTwist := fun rho tau j t ht => by
        obtain ⟨eta,hEta,h⟩ := hTwist rho j t
        rw [original_bordered_physical_twist_unique j rho tau eta t ht hEta]
        exact congrArg Subtype.val h }
  exact ⟨C₁,rfl⟩

#print axioms reindexOriginalFNCoordinates
#print axioms original_marked_comparison_rebase_at_cuff
#print axioms original_bordered_chart_of_marked_common_cuff_traces

end WP.V5.BoundaryRelabelProposal
