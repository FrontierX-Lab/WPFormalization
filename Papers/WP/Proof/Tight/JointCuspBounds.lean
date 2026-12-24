import Papers.WP.Proof.Tight.JointCuspAdapted
import Papers.WP.Proof.Tight.JointCuspClass

/-! The length of every competing geodesic of the prescribed type
is read by a coset of the very same cuff. A winning marked point
therefore already satisfies the physical integration bound. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspBounds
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
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable {g p k : ℕ} (hs : Stable g p) (i : Fin p) (J : Finset (Fin k))
  (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j) (Slices : ClassicalBorderedSlices W₀)

local notation "D" => cut g i J
local notation "nn" => p + (k + 1)
local notation "hg₀" => CuspCells.more_stable k hs
local notation "hA₀" => append_nonneg L hL (k + 1)
local notation "A₀" => Fin.append L (fun _ : Fin (k + 1) => (0 : ℝ))
local notation "S₀" => (W₀).typeData g nn hg₀
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g nn hg₀
local notation "X₀" => BorderedWP.MarkedClass (P₀) (A₀)
local notation "Y₀" => PositiveLengths 1 × ((Fin 1 → ℝ) × CutFNPositiveChildren (D))

open CuspChoice

section Chart

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {M : GeometricMarkingGroup P} {E : ReferencePants R P g} {A : Fin n → ℝ}
  (C : MeasurablePhysicalFNCoordinates E A) (B : BorderedWP.InversePrecompositionAction P A M)
  (r : Fin (pantsDimension g n))

lemma interior (a : PSLAxis R.val) (c : Cycle P) (h : referenceUnorientedWord a.deck = c.val) :
    ¬ ∃ t, boundary P t = c := by
  rintro ⟨t, rfl⟩
  have ha : pslConjugateOrInverse (P.generator t) a.deck :=
    pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact h.symm)
  exact CuspUnique.no_axial P t ha (pslConjugateOrInverse_equivalence.refl a.deck)
    ⟨a.axis, a.isometry, a.period, a.period_pos, a.translates⟩ (Commute.refl _)

lemma read (x y : BorderedWP.MarkedClass P A)
    (h : BorderedWP.forgetMarking P A x = BorderedWP.forgetMarking P A y)
    (c : Cycle P) (hc : ¬ ∃ t, boundary P t = c)
    (hw : c.val ∈ ReferenceWordOrbit M (E.axis r).deck) :
    ∃ d, radius C r (move (E := E) B r d x) = cycleLength y c := by
  classical
  let f := fun z : ℝ => if z = cycleLength y c then (1 : ℝ≥0∞) else 0
  have hF : referenceOrbitLengthTest M (E.axis r).deck f (BorderedWP.forgetMarking P A y) ≠ 0 := by
    obtain ⟨ρ, hρ⟩ := Quot.exists_rep y
    have he : BorderedWP.toMarkedClass ρ = y := hρ
    rw [← he]
    change referenceOrbitLengthTest M (E.axis r).deck f (BorderedWP.toModuli ρ) ≠ 0
    rw [referenceOrbitLengthTest_toModuli, ne_eq, ENNReal.tsum_eq_zero]
    intro hz
    have heq := hz ⟨c.val, hw⟩
    change f (referenceWordLength ρ c.val) = 0 at heq
    have hk : cycleLength y c = referenceWordLength ρ c.val := by
      rw [← he, cycleLength_interior ρ c hc]
    exact one_ne_zero ((show f (referenceWordLength ρ c.val) = 1 by simp [f, hk]).symm.trans heq)
  rw [← h, positive_orbit_test_as_coset_sum M C B r f x] at hF
  by_contra! hn
  exact hF (ENNReal.tsum_eq_zero.mpr fun d => ite_eq_right (hn d))

end Chart

local notation "B₀" => (N₀).family.action (A₀) hA₀

set_option maxHeartbeats 1300000 in
-- The planar labelled edge is taken on the original coherent lift.
def Labelled {g' p' k' : ℕ} (i' : Fin p') (J' : Finset (Fin k'))
    {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val (p' + (k' + 1))}
    (T : ReferencePants R P g') (m : Fin 1 ↪ Fin (pantsDimension g' (p' + (k' + 1)))) : Prop := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  exact Nonempty ((CuspAdapted.diagram l P (T.axis ∘ m)
    (CuspAdapted.simple T m)).Isomorphism (CuspShore.cut g' i' J'))

set_option maxHeartbeats 1800000 in
-- Recover the original WP marking of the surface before reading cycle lengths.
theorem competitor
    (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin 1 ↪ Fin (pantsDimension g nn))
    (hJ : Labelled i J E j) (x : X₀)
    (X : actualWPModuli g nn (A₀))
    (hX : BorderedWP.forgetMarking (P₀) (A₀) x =
      actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀ X)
    (c : Cycle (P₀)) (hc : CuspCells.candidate hs k (i, J) c) :
    ∃ d, radius C (j 0) (move (E := E) (B₀) (j 0) d x) = CuspCells.length hs k L c X := by
  let M := (S₀).markingGroup
  let l := classicalLift (Deck (R₀).val) (R₀).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  let y := marking g nn (A₀) X
  have hy : BorderedWP.forgetMarking (P₀) (A₀) y =
      actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀ X :=
    (exists_marking g nn hg₀ (A₀) hA₀).choose_spec.2 X
  obtain ⟨b, hb, he, hp, hj⟩ := hc
  obtain ⟨e⟩ := hJ
  obtain ⟨e'⟩ := CuspClass.classify i J l (P₀) E b hb hp hj
  apply read C (B₀) (j 0) x y (hX.trans hy.symm) c (interior (b 0) c he)
  rw [← he]
  exact CuspClass.orbit i J l (P₀) M (E.axis ∘ j) b (CuspAdapted.simple E j) hb e e'

set_option maxHeartbeats 1300000 in
-- A selected surface has at least one competitor in the labelled class.
theorem bound
    (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin 1 ↪ Fin (pantsDimension g nn))
    (hJ : Labelled i J E j) (x : X₀)
    (X : actualWPModuli g nn (A₀))
    (hX : BorderedWP.forgetMarking (P₀) (A₀) x =
      actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀ X)
    (h : X ∈ CuspCells.region hs k L (i, J))
    (hm : Minimal C (B₀) (j 0) x) :
    radius C (j 0) x ≤ L i := by
  obtain ⟨c, hc, ht⟩ := CuspCells.hit hs k L (i, J) X h
  obtain ⟨d, hd⟩ := competitor hs i J L hL Slices E C j hJ x X hX c hc
  exact (hm d).trans (hd.trans_le ht.2)

end WP.V5.GenuineChildCut.CuspBounds
end
