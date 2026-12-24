import Papers.WP.Proof.Tight.JointCuspType
import Papers.WP.Proof.Tight.JointCuspMatch

/-! A separating cusp label is determined almost everywhere by its
length. The comparison includes simple axes of all other labelled types. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspGeneric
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

open CuspChoice

section Chart

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {M : GeometricMarkingGroup P} {E : ReferencePants R P g} {L : Fin n → ℝ}
  (C : MeasurablePhysicalFNCoordinates E L) (B : BorderedWP.InversePrecompositionAction P L M)
  (i : Fin (pantsDimension g n))

local notation "X" => BorderedWP.MarkedClass P L
open CuspTie

set_option maxHeartbeats 1500000 in
-- The other axis need only be simple, and may have a different cut descriptor.
include B in
theorem crossing (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] (hS : SeparatingPresentation.{0} (E.sides i))
    (a : PSLAxis R.val) (c : Cycle P) (ha : referenceUnorientedWord a.deck = c.val)
    (hc : CuspCrossing.Crosses (E.axis i) (E.sides i) a.deck) :
    ∀ᵐ x ∂C.measure, radius C i x ≠ cycleLength x c := by
  have hr : Measurable (radius C i) := (measurable_pi_apply i).comp
    (measurable_fst.comp (measurable_subtype_coe.comp C.chart.measurable))
  rw [ae_iff]
  simp only [ne_eq, not_not]
  apply chart_null C i _ (measurableSet_eq_fun hr (measurable_cycleLength c))
  intro x _
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep x
  have hx : BorderedWP.toMarkedClass ρ = x := hρ
  choose τ hτ using C.physicalTwists ρ i
  have hs (t) : ∃ F, SeparatingTwistRelation (E.sides i) ρ.val (τ t).val F t := by
    obtain ⟨F, h | h⟩ := hτ t
    · exact ⟨F, h.2⟩
    obtain ⟨S, _, h⟩ := h
    exact ⟨F, cut_side_readout_of_nonseparatingTwistRelation S ρ.val (τ t).val F t h⟩
  obtain ⟨A, hA⟩ := hs 0
  have hf := CuspCrossing.finite (E.axis i) (E.sides i) ρ (fun t => (τ t).val) A hA.1 hs
    l hS _ hc (fun t => CuspMinimum.axial B (τ t) a 1) (radius C i x)
  apply hf.subset
  intro t ht
  have he : twist C i x t = BorderedWP.toMarkedClass (τ t) := by
    apply C.chart.injective
    rw [twist, C.chart.apply_symm_apply, ← hx, C.actualTwist _ _ _ _ (hτ t)]
  change radius C i (twist C i x t) = _ at ht
  rw [twist_radius, he, cycleLength_interior (τ t) c (CuspBounds.interior a c ha),
    ← ha, referenceWordLength_mk] at ht
  exact ht.symm

end Chart
variable {g n : ℕ} (hs : Stable g n) (Slices : ClassicalBorderedSlices W₀)
  (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j)

local notation "S₀" => (W₀).typeData g n hs
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g n hs
local notation "M₀" => (S₀).markingGroup
local notation "μ₀" => BorderedWP.markedFNMeasure ((N₀).family.coordinates L hL)
local notation "B₀" => (N₀).family.action L hL

set_option maxHeartbeats 2100000 in
-- Compare the fixed physical slot to the countable catalogue of all simple cycles.
theorem measured (l : SL2Lift (Deck (R₀).val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E L)
    (i : Fin (pantsDimension g n))
    (hC : C.measure = (μ₀)) (hS : SeparatingPresentation.{0} (E.sides i)) :
    ∀ᵐ x ∂(μ₀), ∀ c : Cycle (P₀), (¬ ∃ r, boundary (P₀) r = c) →
      radius C i x = cycleLength x c → referenceUnorientedWord (E.axis i).deck = c.val := by
  apply ae_all_iff.mpr
  intro c
  by_cases hc : ∃ r, boundary (P₀) r = c
  · exact Filter.Eventually.of_forall fun _ h => (h hc).elim
  rcases c.property with ⟨r, hr⟩ | ⟨b, hb, hb'⟩
  · exact (hc ⟨r, Subtype.ext hr⟩).elim
  by_cases h : CuspCrossing.Crosses (E.axis i) (E.sides i) b.deck
  · have ht := crossing C (B₀) i l hS b c hb h
    rw [hC] at ht
    exact ht.mono fun _ hx _ he => (hx he).elim
  rcases CuspStays.dichotomy l E i b h with h | h
  · have hp := CuspMeasured.disjoint hs Slices L hL l (E.axis i) b (E.simple i) hb' h
    filter_upwards [hp] with x hx
    intro _ he
    obtain ⟨ρ, hρ⟩ := Quot.exists_rep x
    have heq : BorderedWP.toMarkedClass ρ = x := hρ
    rw [← heq, cycleLength_interior ρ c hc, ← hb, referenceWordLength_mk] at he
    exact (hx ρ hρ ((C.actualLength ρ i).symm.trans he)).elim
  exact Filter.Eventually.of_forall fun _ _ _ => (Quot.sound h).trans hb

section Transfer

variable {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
  {M : GeometricMarkingGroup P} {T : ReferencePants R P g} {A : Fin n → ℝ}
  (C : MeasurablePhysicalFNCoordinates T A) (B : BorderedWP.InversePrecompositionAction P A M)
  (i : Fin (pantsDimension g n))

local notation "X" => BorderedWP.MarkedClass P A

def Generic (x : X) : Prop :=
  ∀ c : Cycle P, (¬ ∃ r, boundary P r = c) →
    radius C i x = cycleLength x c → referenceUnorientedWord (T.axis i).deck = c.val

set_option maxHeartbeats 1800000 in
-- A change of the measurable section acts on the complete simple catalogue.
include B in
theorem orbit (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] (x y : X) (hx : Generic C i x)
    (hxy : BorderedWP.forgetMarking P A y = BorderedWP.forgetMarking P A x)
    (c : Cycle P) (hc : ¬ ∃ r, boundary P r = c) (he : radius C i x = cycleLength y c) :
    c.val ∈ ReferenceWordOrbit M (T.axis i).deck := by
  rcases c.property with ⟨t, ht⟩ | ⟨b, hb, hb'⟩
  · exact (hc ⟨t, Subtype.ext ht⟩).elim
  obtain ⟨k, hk⟩ := (B.orbit_fibres y x).mp hxy
  let _ := M.inner_normal
  obtain ⟨d, hd⟩ := QuotientGroup.mk_surjective k
  have hd' : mappingClassOf P M d = k := hd
  let j : Fin 1 ↪ Fin (pantsDimension g n) :=
    ⟨fun _ => i, fun t u _ => Subsingleton.elim t u⟩
  let p : Fin 1 → PSLAxis R.val := fun _ => b
  have hp : IsSimpleCut R.val p :=
    ⟨fun _ => hb', fun r s h => (h (Subsingleton.elim r s)).elim⟩
  obtain ⟨D', hD, _⟩ := exists_actual_reference_pants_extending_simple_cut R l P T p hp j
  obtain ⟨D'', hD'⟩ := exists_actual_geometric_marking_pants_image l D' d.val
    ((M.geometric_mem d.val).mp d.property)
  have hw : (D''.axis i).deck = d.val b.deck := by
    rw [hD']
    exact congrArg (fun a : PSLAxis R.val => d.val a.deck) (hD 0)
  let c' : Cycle P :=
    ⟨referenceUnorientedWord (D''.axis i).deck, Or.inr ⟨D''.axis i, rfl, D''.simple i⟩⟩
  have hi : ¬ ∃ r, boundary P r = c' := CuspBounds.interior (D''.axis i) c' rfl
  have ht : cycleLength x c' = cycleLength y c := by
    obtain ⟨ρ, hρ⟩ := Quot.exists_rep y
    have hy : BorderedWP.toMarkedClass ρ = y := hρ
    change B.action.smul k y = x at hk
    rw [← hk, ← hy, ← hd', B.on_representatives, cycleLength_interior _ c' hi,
      cycleLength_interior ρ c hc, ← hb, referenceWordLength_mk]
    change physicalLength (ρ.val.hom (d.val.symm (D''.axis i).deck)) = _
    rw [hw, MulEquiv.symm_apply_apply]
    rfl
  have h := hx c' hi (he.trans ht.symm)
  change referenceUnorientedWord (T.axis i).deck =
    referenceUnorientedWord (D''.axis i).deck at h
  rw [hw] at h
  obtain ⟨r, hr⟩ := pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact h)
  rw [← hb]
  refine ⟨d⁻¹, Quot.sound ⟨d.val.symm r, ?_⟩⟩
  rcases hr with hr | hr
  · left
    have hd := congrArg d.val.symm hr
    rw [map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply] at hd
    exact hd
  right
  have hd := congrArg d.val.symm hr
  rw [map_mul, map_mul, map_inv, map_inv, MulEquiv.symm_apply_apply] at hd
  exact hd

end Transfer

section Labels

lemma single_eq {R : CofiniteSurfaceGroup}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (P : PeripheralSystem R.val n) (a b : Fin 1 → PSLAxis R.val)
    (ha : IsSimpleCut R.val a) (hb : IsSimpleCut R.val b)
    (h : referenceUnorientedWord (a 0).deck = referenceUnorientedWord (b 0).deck) :
    CuspAdapted.diagram l P a ha = CuspAdapted.diagram l P b hb := by
  have he : prescribedNativeTuple R.val l a = prescribedNativeTuple R.val l b := by
    funext t
    have ht : t = 0 := Subsingleton.elim _ _
    subst t
    apply WP.V5.Stage1.FinitePrimitive.primitive_trace_injective l.group
    apply (WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l).injective.image_injective
    rw [prescribedNativeTuple_trace, prescribedNativeTuple_trace]
    exact (pslAxisTrace_eq_of_conjugateOrInverse (a 0) (b 0)
      (pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact h))).symm
  unfold CuspAdapted.diagram
  generalize_proofs
  congr 1

variable {p k : ℕ} (st : Stable g p)

local notation "N" => p + (k + 1)
local notation "R₁" => actualWPReference g N (CuspCells.more_stable k st)
local notation "P₁" => actualWPPeripheral g N (CuspCells.more_stable k st)

lemma labels {u v : Fin p × Finset (Fin k)}
    (e : (cut g u.1 u.2).Isomorphism (cut g v.1 v.2)) : u = v := by
  obtain ⟨f, _, _, h, _⟩ := e
  have h₀ := h (Fin.natAdd p 0)
  rw [distinguished, distinguished] at h₀
  have hi : u.1 = v.1 := by
    have ht := h (Fin.castAdd (k + 1) u.1)
    rw [outer_vertex, outer_vertex, ite_eq_left rfl, h₀] at ht
    by_contra hn
    rw [ite_eq_right hn] at ht
    exact (by decide : (0 : Fin 2) ≠ 1) ht
  have hJ : u.2 = v.2 := by
    ext a
    have ht := h (Fin.natAdd p a.succ)
    rw [free_vertex, free_vertex] at ht
    have hn := f.injective.ne (by decide : (1 : Fin 2) ≠ 0)
    rw [h₀] at hn
    by_cases ha : a ∈ u.2 <;> by_cases hb : a ∈ v.2 <;>
      simp [ha, hb, h₀, hn] at ht ⊢
  exact Prod.ext hi hJ

set_option maxHeartbeats 2000000 in
-- A simple class cannot be charged to two distinct labels.
lemma unique {u v : Fin p × Finset (Fin k)}
    (c : Cycle (P₁)) (hu : CuspCells.candidate st k u c)
    (hv : CuspCells.candidate st k v c) : u = v := by
  let l := classicalLift (Deck (R₁).val) (R₁).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₁).val) (R₁).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₁).val) (R₁).val.property.2
  let T := actualWPPants g N (CuspCells.more_stable k st)
  obtain ⟨a, ha, he, hp, hj⟩ := hu
  obtain ⟨b, hb, hf, hq, hm⟩ := hv
  obtain ⟨I⟩ := CuspClass.classify u.1 u.2 l (P₁) T a ha hp hj
  have hB : Nonempty ((CuspAdapted.diagram l (P₁) b hb).Isomorphism (cut g v.1 v.2)) :=
    CuspClass.classify v.1 v.2 l (P₁) T b hb hq hm
  rw [← single_eq l (P₁) a b ha hb (he.trans hf.symm)] at hB
  obtain ⟨J⟩ := hB
  exact labels (I.symm.trans J)

end Labels

end WP.V5.GenuineChildCut.CuspGeneric
end
