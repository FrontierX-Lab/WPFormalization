import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedRelabelCoordinateFibre
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedFNCuffMeasure

/-! Literal preservation of each common physical twist gives the
translation covariance required in the original one-cuff measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements
open WP.V5.Local.Representation WP.V5.Local.Joint

theorem original_bordered_common_cuff_twist_covariance
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D₀ D₁ : ReferencePants R P g} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (C₀ : BorderedWP.ClassicalFNCoordinates D₀ L)
    (C₁ : BorderedWP.ClassicalFNCoordinates D₁ (L ∘ σ))
    (r : PeripheralRelabelling P σ) (j : Fin (pantsDimension g n))
    (hPhysical : ∀ (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ),
      BorderedWP.PhysicalTwistRelation D₀ j rho tau t →
        BorderedWP.PhysicalTwistRelation D₁ j (r.move P L rho) (r.move P L tau) t)
    (p : PositiveFNDomain g n) (t : ℝ) :
    let T := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
    T (borderedFNTwistCoordinate j p t) = borderedFNTwistCoordinate j (T p) t := by
  obtain ⟨rho,hrho⟩ := Quot.exists_rep (C₀.chart.symm p)
  have hP : C₀.chart (BorderedWP.toMarkedClass rho) = p := by
    change Quot.mk _ rho = C₀.chart.symm p at hrho
    rw [BorderedWP.toMarkedClass,hrho,C₀.chart.apply_symm_apply]
  obtain ⟨tau,hτ,_⟩ := C₀.physicalTwists rho j t
  have h₀ : C₀.chart (BorderedWP.toMarkedClass tau) = borderedFNTwistCoordinate j p t := by
    apply Subtype.ext
    rw [C₀.actualTwist rho tau _ _ hτ,hP]
    rfl
  have h₁ : C₁.chart (BorderedWP.toMarkedClass (r.move P L tau)) =
      borderedFNTwistCoordinate j (C₁.chart (BorderedWP.toMarkedClass (r.move P L rho))) t :=
    Subtype.ext (C₁.actualTwist _ _ _ _ (hPhysical rho tau t hτ))
  change C₁.chart (r.markedHomeomorph P L (C₀.chart.symm (borderedFNTwistCoordinate j p t))) =
    borderedFNTwistCoordinate j (C₁.chart (r.markedHomeomorph P L (C₀.chart.symm p))) t
  rw [← h₀,← hP,C₀.chart.symm_apply_apply,C₀.chart.symm_apply_apply]
  exact h₁

private theorem fnCuffCoordinates_common_twist_apply {g n : ℕ}
    (i : Fin (pantsDimension g n)) (j : {j // j ≠ i}) (t : ℝ) (p : FNCoordinateSpace g n) :
    fnCuffCoordinates i (p.1,fun k => p.2 k + if k = j.val then t else 0) =
      ((fnCuffCoordinates i p).1,(fnCuffCoordinates i p).2+(Pi.single j t : OtherCuffVector i)) := by
  simp only [fnCuffCoordinates_apply]
  refine Prod.ext ?_ ?_
  · dsimp only
    simp only [ite_eq_right j.property.symm,add_zero]
  · funext k
    change p.2 k.val + (if k.val = j.val then t else 0) = p.2 k.val + ((Pi.single j t : OtherCuffVector i) k)
    by_cases hk : k = j
    · subst k
      simp only [ite_true,Pi.single_eq_same]
    · have hv : k.val ≠ j.val := fun h => hk (Subtype.ext h)
      simp only [ite_eq_right hv,Pi.single_eq_of_ne hk]

theorem fnCuffCoordinates_extends_common_twist_map {g n : ℕ}
    (i : Fin (pantsDimension g n)) (f : PositiveFNDomain g n → PositiveFNDomain g n)
    (hCov : ∀ (p : PositiveFNDomain g n) (j : {j // j ≠ i}) (t : ℝ),
      f (borderedFNTwistCoordinate j.val p t) = borderedFNTwistCoordinate j.val (f p) t) :
    let U := fnCuffCoordinates i ∘ coordinateMapExtend f ∘ (fnCuffCoordinates i).symm
    ∀ (x : (OtherCuffVector i × ℝ) × ℝ) (s : OtherCuffVector i) (j : {j // j ≠ i}) (t : ℝ),
      U (x,s+(Pi.single j t : OtherCuffVector i)) = ((U (x,s)).1,(U (x,s)).2+(Pi.single j t : OtherCuffVector i)) := by
  classical
  intro U x s j t
  let a := fnCuffCoordinates i
  let p := a.symm (x,s)
  let shift (q : FNCoordinateSpace g n) : FNCoordinateSpace g n :=
    (q.1,fun k => q.2 k + if k = j.val then t else 0)
  have hShift : a (shift p) = (x,s+(Pi.single j t : OtherCuffVector i)) := by
    rw [fnCuffCoordinates_common_twist_apply]
    change ((a p).1,(a p).2+(Pi.single j t : OtherCuffVector i)) = _
    rw [a.apply_symm_apply]
  have hCone : shift p ∈ fnPositiveCone g n ↔ p ∈ fnPositiveCone g n := Iff.rfl
  have hExt : coordinateMapExtend f (shift p) = shift (coordinateMapExtend f p) := by
    by_cases hp : p ∈ fnPositiveCone g n
    · have hps := hCone.mpr hp
      rw [coordinateMapExtend,dite_eq_left hps,coordinateMapExtend,dite_eq_left hp]
      exact congrArg Subtype.val (hCov ⟨p,hp⟩ j t)
    · rw [coordinateMapExtend,dite_eq_right (fun h => hp (hCone.mp h)),coordinateMapExtend,dite_eq_right hp]
  change a (coordinateMapExtend f (a.symm (x,s+(Pi.single j t : OtherCuffVector i)))) =
    ((a (coordinateMapExtend f p)).1,(a (coordinateMapExtend f p)).2+(Pi.single j t : OtherCuffVector i))
  rw [← hShift,a.symm_apply_apply,hExt]
  exact fnCuffCoordinates_common_twist_apply i j t _

theorem fnCuffCoordinates_extends_common_physical_twist {g n : ℕ}
    (i : Fin (pantsDimension g n)) (f : PositiveFNDomain g n ≃ₜ PositiveFNDomain g n)
    (hCov : ∀ (p : PositiveFNDomain g n) (j : {j // j ≠ i}) (t : ℝ),
      f (borderedFNTwistCoordinate j.val p t) = borderedFNTwistCoordinate j.val (f p) t) :
    let U := fnCuffCoordinates i ∘ coordinateExtend f ∘ (fnCuffCoordinates i).symm
    ∀ (x : (OtherCuffVector i × ℝ) × ℝ) (s : OtherCuffVector i) (j : {j // j ≠ i}) (t : ℝ),
      U (x,s+(Pi.single j t : OtherCuffVector i)) = ((U (x,s)).1,(U (x,s)).2+(Pi.single j t : OtherCuffVector i)) :=
  fnCuffCoordinates_extends_common_twist_map i f hCov

#print axioms original_bordered_common_cuff_twist_covariance
#print axioms fnCuffCoordinates_extends_common_twist_map
#print axioms fnCuffCoordinates_extends_common_physical_twist

end WP.V5.BoundaryRelabelProposal
