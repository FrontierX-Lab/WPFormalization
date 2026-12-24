import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativePhysicalWaistInCoarseChamber
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MeasuredCuspSlideInduction
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeChambers

/-! Keep the actual prescribed spectator axes while rebasing the original waist
and choosing the replacement waist by their common native lift. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

variable {R : CofiniteSurfaceGroup} (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {g n : ℕ} {P : PeripheralSystem R.val n} (D : ReferencePants R P g)

local notation "m" => pantsDimension g n
local notation "π" => liftHomeomorph R.val l
local notation "κ" => (actualReferencePantsCut R l P D).classes

/-- The exact primitive classes in a reference decomposition reconstruct
the cutoff data from the actual quotient trace of each original axis. -/
theorem original_reference_pants_native_tuple_of_trace
    (a : Fin m → Classes.Primitive l.group)
    (hTrace : ∀ j, π '' Classes.trace l.group (a j) = curveTrace (D.axis j)) :
    κ = a := by
  funext j
  apply WP.V5.Stage1.FinitePrimitive.primitive_trace_injective l.group
  apply (π).injective.image_injective
  rw [hTrace j,(actualReferencePantsCut R l P D).class_eq j,Classes.trace_classOf,image_image]
  rfl

/-- Rebase only the specified old waist and construct the new genuine original
reference pants with the unchanged physical axes at all spectator indices. -/
theorem original_reference_pants_of_rebased_native_waists
    (e : Fin m) (a : Fin m → Classes.Primitive l.group)
    (hKeep : ∀ j, j ≠ e → a j = κ j)
    (hSimple : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (a i)).axis)
      (Ico 0 (Classes.length l.group (a i))))
    (hDisj : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (a i)) (Classes.trace l.group (a j)))
    (H : ↥(complement l.group (orderedCut l.group κ)) ≃ₜ ↥(complement l.group (orderedCut l.group a)))
    (δ γ : l.group) :
    ∃ (D₀ E : ReferencePants R P g),
      D₀.axis e = nativeShiftedPhysicalWaist R l (κ e) δ ∧
      E.axis e = nativeShiftedPhysicalWaist R l (a e) (δ*γ) ∧
      (∀ j, j ≠ e → D₀.axis j = D.axis j ∧ E.axis j = D.axis j) ∧
      (∀ j, curveTrace (D.axis j) = curveTrace (D₀.axis j)) ∧
      (∀ j, π '' Classes.trace l.group (a j) = curveTrace (E.axis j)) ∧
      (actualReferencePantsCut R l P E).classes = a := by
  classical
  let C := actualReferencePantsCut R l P D
  let p := nativeShiftedPhysicalWaist R l (κ e) δ
  let b := nativeShiftedPhysicalWaist R l (a e) (δ*γ)
  let f := Function.update D.axis e p
  let q := Function.update D.axis e b
  have hOld (j : Fin m) : π '' Classes.trace l.group (κ j) = curveTrace (D.axis j) := by
    rw [C.class_eq j,Classes.trace_classOf,image_image]
    rfl
  have hP := nativeShiftedPhysicalWaist_trace_simple R l (κ e) δ (C.simple e)
  have hB := nativeShiftedPhysicalWaist_trace_simple R l (a e) (δ*γ) (hSimple e)
  have hF (j : Fin m) : π '' Classes.trace l.group (κ j) = curveTrace (f j) := by
    by_cases hj : j = e
    · subst j
      simpa only [f,Function.update_self] using hP.1
    · simpa only [f,Function.update_of_ne hj] using hOld j
  have hQ (j : Fin m) : π '' Classes.trace l.group (a j) = curveTrace (q j) := by
    by_cases hj : j = e
    · subst j
      simpa only [q,Function.update_self] using hB.1
    · simpa only [q,Function.update_of_ne hj,hKeep j hj] using hOld j
  have hFS (j : Fin m) : InjOn (projection R.val ∘ (f j).axis) (Ico 0 (f j).period) := by
    by_cases hj : j = e
    · subst j
      simpa only [f,Function.update_self] using hP.2
    · simpa only [f,Function.update_of_ne hj,Function.comp_def] using D.simple j
  have hQS (j : Fin m) : InjOn (projection R.val ∘ (q j).axis) (Ico 0 (q j).period) := by
    by_cases hj : j = e
    · subst j
      simpa only [q,Function.update_self] using hB.2
    · simpa only [q,Function.update_of_ne hj,Function.comp_def] using D.simple j
  obtain ⟨D₀,hD₀,_⟩ := original_reference_pants_of_native_complement_homeomorph R l P D κ κ
    f hOld hF hFS C.disjoint (Homeomorph.refl _)
  obtain ⟨E,hE,_⟩ := original_reference_pants_of_native_complement_homeomorph R l P D κ a
    q hOld hQ hQS hDisj H
  have hNew (j : Fin m) : π '' Classes.trace l.group (a j) = curveTrace (E.axis j) := by
    rw [hE]; exact hQ j
  refine ⟨D₀,E,?_,?_,?_,?_,hNew,original_reference_pants_native_tuple_of_trace l E a hNew⟩
  · simp only [hD₀,f,Function.update_self,p]
  · simp only [hE,q,Function.update_self,b]
  · intro j hj
    simp only [hD₀,hE,f,q,Function.update_of_ne hj,true_and]
  · intro j
    rw [hD₀,←hF,←hOld]

#print axioms original_reference_pants_native_tuple_of_trace
#print axioms original_reference_pants_of_rebased_native_waists

end WP.V5.BoundaryRelabelProposal
