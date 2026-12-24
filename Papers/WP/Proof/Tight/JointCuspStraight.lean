import Papers.WP.Proof.Tight.JointCuspExchange
import Papers.WP.Proof.Local.ConformalWitness.ParabolicLoops.SimplePrimitive
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCornerLoopStraightening
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTwoArcCornerLoop

/-! Straighten a simple lifted loop without discarding parabolic endpoints. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspStraight
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open WP.V5.Local.CoreSL WP.Geometry.HyperbolicModel.FreeLoops
open WP.V5.Local.ConformalWitness.ParabolicLoops
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
  (d : Deck R.val)

lemma boundary_of_parabolic (h : IsParabolicPSL (d : PSL2))
    (hp : ∀ b : Deck R.val, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ d) :
    ∃ i, (boundary P i).val = referenceUnorientedWord d := by
  obtain ⟨i, y, z, _, hz⟩ := (P.complete d).mp h
  let b : Deck R.val := y * P.generator i * y⁻¹
  have hPow : d = b ^ z := by
    rw [←show (MulAut.conj y) (P.generator i) = b from rfl, ← map_zpow, MulAut.conj_apply]
    exact hz
  refine ⟨i, Quot.sound ?_⟩
  refine ⟨y, ?_⟩
  rcases eq_or_inv_of_primitive_zpow b d hp z hPow with h | h
  · exact Or.inl h
  right
  rw [h]
  dsimp [b]
  group

def Embedded : Prop :=
  ∃ F : C(I, ℍ), F 1 = (d : PSL2) • F 0 ∧
    InjOn (projection R.val ∘ F) (Ico (0 : I) 1)

set_option maxHeartbeats 1000000 in
-- Each nontrivial simple loop closes at an actual primitive deck generator.
theorem realize (hd : d ≠ 1) (h : Embedded d) :
    (∃ i, (boundary P i).val = referenceUnorientedWord d) ∨
      ∃ y : ActualSimpleOriginalCurve R.val, y.val.deck = d := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨F, hF, hi⟩ := h
  let γ := l.equivalence.symm d
  have he : l.equivalence γ = d := l.equivalence.apply_symm_apply _
  have hn : γ ≠ 1 := fun h => hd (he.symm.trans (h ▸ map_one l.equivalence))
  have ht : F 1 = (γ : SL(2, ℝ)) • F 0 := by rw [hF, ← he, lift_action]
  let f := SubgroupLoops.projectedLoop l.group F γ ht
  have hs : f.Simple := by
    intro s hs t ht heq
    exact hi hs ht (congrArg
      (WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l) heq)
  rcases lt_or_eq_of_le (abs_trace_ge_two l.group γ) with hh | hh
  · obtain ⟨a, _, ha, _⟩ := actual_simple_primitive_axis_with_original_loop_period
      (R := R) l f hs F (fun _ => rfl) γ ht hh
    exact Or.inr ⟨a, ha.trans he⟩
  left
  have hh₀ : (d : PSL2) ≠ 1 := fun h => hd (Subtype.ext h)
  apply boundary_of_parabolic P d
  · refine (parabolic_iff_not_axial_of_deck R.val _ d.property hh₀).mpr ?_
    rw [← he, ← l.projects, isAxial_mk_iff]
    exact not_lt_of_ge hh.symm.le
  intro b m hm hpow
  apply primitive_of_simple_parabolic_lift l.group f hs F (fun _ => rfl)
    γ ht hn hh.symm (l.equivalence.symm b) m hm
  rw [← map_pow, hpow]

theorem cycle_of_embedded (hd : d ≠ 1) (h : Embedded d) :
    ∃ c : Cycle P, c.val = referenceUnorientedWord d := by
  rcases realize P d hd h with ⟨i, hi⟩ | ⟨y, rfl⟩
  · exact ⟨boundary P i, hi⟩
  exact ⟨CuspAxisTest.cycle P y, rfl⟩

end WP.V5.GenuineChildCut.CuspStraight
end
