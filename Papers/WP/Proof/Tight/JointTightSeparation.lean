import Papers.WP.Proof.Tight.JointTightAnnulus
import Papers.WP.Proof.Tight.JointTightPhysical
import Papers.WP.Proof.Tight.JointTightMark
import Papers.WP.Proof.Tight.JointTightRawScales
import Papers.WP.Proof.Local.GenuineCutModuli.ActualLabelledOrbitMembership

/-! A planar filled vertex cannot have degree one or two when
the essential capped words of different edges are distinct. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightStable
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
open Protected CuspDefect

open WP.V5.Local.Statements PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest


open WP.Critical WP.Critical.CutGraphData TightChildPieces
variable {n k : ℕ} {R S : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}

open WP.V5.CutComponentFamily

variable (D : MulticurveCutData n k) (c : Fin D.components)

theorem outbound (hc : D.ConnectedWithin Finset.univ) (hq : 2 ≤ D.components) :
    ∃ s : Edge D c, ∀ t : Edge D c, s.val.1 = t.val.1 → s = t := by
  have hU : ({c} : Finset _) ≠ Finset.univ := by
    intro h
    have h' := congrArg Finset.card h
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h'
    omega
  obtain ⟨e, _, i, hi, ho, _⟩ := CuspLast.exit_edge D hc c {c} (by simp) hU
  simp only [Finset.mem_singleton] at hi ho
  refine ⟨⟨(e, i.rev), hi⟩, ?_⟩
  rintro ⟨⟨f, j⟩, h⟩ rfl
  have hn : i ≠ j := fun he => ho (by rw [he]; exact h)
  apply Subtype.ext
  change (e, i.rev) = (e, j)
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

variable (u : Fin k → PSLAxis R.val) (Q : PeripheralSystem S.val (D.boundaryCount c))
    (j : Deck S.val →* Deck R.val) (h : CuspTag.Side P u D c Q j)

include h in
lemma side (d : Fin (degree D c)) :
    word P 0 (u ((Fintype.equivFin (Edge D c)).symm d).val.1).deck =
      word P 0 (j ((CuspMask.rename Q (order D c)).generator (d.castAdd (cuspCount D c)))) := by
  change _ = word P 0 (j (Q.generator (order D c _)))
  rw [edge]
  exact Quot.sound (Or.inl (h.2.1 _))

include h in
lemma descend (a b : Deck S.val) (he :
    word (CuspMask.rename Q (order D c)) (degree D c) a =
      word (CuspMask.rename Q (order D c)) (degree D c) b) :
    word P 0 (j a) = word P 0 (j b) :=
  CuspTransfer.descend j (degree D c) 0 (TightParent.free D u c Q j h)
    (a := referenceUnorientedWord a) (b := referenceUnorientedWord b) he

include h in
theorem sphere (hc : D.ConnectedWithin Finset.univ) (hq : 2 ≤ D.components)
    (E : ReferencePants S Q 0) (hn : ∀ i, word P 0 (u i).deck ≠ word P 0 1)
    (hi : Injective (fun i => word P 0 (u i).deck)) : 3 ≤ degree D c := by
  by_contra! hm
  obtain ⟨s, hs⟩ := outbound D c hc hq
  let e := Fintype.equivFin (Edge D c)
  let d : Fin (degree D c) := e s
  let T := CuspMask.rename Q (order D c)
  have ha : word T (degree D c) (T.generator (d.castAdd (cuspCount D c))) ≠
      word T (degree D c) 1 := by
    intro hw
    have ht := descend D c u Q j h _ _ hw
    rw [map_one] at ht
    exact hn _ ((side D c u Q j h d).trans ht)
  obtain ⟨b, hb, he⟩ := TightAnnulus.collapse T (reindexReferencePants Q (order D c) E)
    d (by omega) ha
  have hf : (e.symm d).val.1 = (e.symm b).val.1 :=
    hi ((side D c u Q j h d).trans ((descend D c u Q j h _ _ he).trans
      (side D c u Q j h b).symm))
  have hd : e.symm d = s := e.symm_apply_apply s
  rw [hd] at hf
  exact hb (e.symm.injective ((hs _ hf).symm.trans hd.symm))

include h in
theorem stable (hc : D.ConnectedWithin Finset.univ) (hq : 2 ≤ D.components)
    (E : ReferencePants S Q (D.genus c)) (hn : ∀ i, word P 0 (u i).deck ≠ word P 0 1)
    (hi : Injective (fun i => word P 0 (u i).deck)) : Stable (D.genus c) (degree D c) := by
  unfold Stable
  by_cases hz : D.genus c = 0
  · rw [hz] at E
    have ht := sphere D c u Q j h hc hq E hn hi
    omega
  obtain ⟨s, _⟩ := outbound D c hc hq
  have d : Fin (degree D c) := Fintype.equivFin (Edge D c) s
  have := d.isLt
  omega

end WP.V5.GenuineChildCut.TightStable
end

/-! Counting strict minima among the actual simple cycles on
a marked reference of the original WP moduli point. A tuple is classified by
its native labelled descriptor. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightSurvey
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
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

open WP.Critical WP.Critical.CutGraphData TightChildPieces
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable {g n k : ℕ} (hg : Stable g n) (Slices : ClassicalBorderedSlices W₀)
    (D : MulticurveCutData n k) (hs : ∀ c, Stable (D.genus c) (degree D c))

local notation "S₀" => (W₀).typeData g n hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g n hg
local notation "A₀" => fun _ : Fin n => (0 : ℝ)
local notation "hA₀" => (fun _ : Fin n => (le_refl (0 : ℝ)))
local notation "X₀" => MarkedClass (P₀) (A₀)
local notation "M₀" => (S₀).markingGroup
local notation "B₀" => (N₀).family.action (A₀) (hA₀)
local notation "ν₀" => (N₀).family.measure (A₀) (hA₀)
local notation "π₀" => forgetMarking (P₀) (A₀)
local notation "K₀" c:max => (W₀).typeData _ _ (TightChildPieces.stable D hs c)
local notation "Q₀" c:max => (K₀ c).referencePeripheral

open TightMark

def flag {R : CofiniteSurfaceGroup} {n k : ℕ} {P : PeripheralSystem R.val n}
    (γ : Fin k → Cycle P) (L : ℝ) : MarkedClass P (fun _ => 0) → ℝ≥0∞ :=
  {q | Minima q L γ}.indicator (fun _ => 1)

lemma measurable_flag {R : CofiniteSurfaceGroup} {n k : ℕ} {P : PeripheralSystem R.val n}
    (γ : Fin k → Cycle P) (L : ℝ) : Measurable (flag γ L) := by
  classical
  apply measurable_const.indicator
  unfold Minima
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  refine (measurableSet_le (measurable_cycleLength (γ i)) measurable_const).inter ?_
  change MeasurableSet {x : MarkedClass P (fun _ => 0) |
    ∀ c : Cycle P, (¬ ∃ j, boundary P j = c) → c ≠ γ i →
      CuspDefect.projection P 0 c.val = CuspDefect.projection P 0 (γ i).val →
      cycleLength x (γ i) < cycleLength x c}
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun c => ?_
  by_cases hc : ∃ j, boundary P j = c
  · simp [hc]
  by_cases he : c = γ i
  · simp [he]
  by_cases hm : CuspDefect.projection P 0 c.val = CuspDefect.projection P 0 (γ i).val
  · simp only [hc, he, hm, not_false_eq_true, true_implies, ne_eq]
    exact measurableSet_lt (measurable_cycleLength (γ i)) (measurable_cycleLength c)
  · simp [hm]

local notation "l₀" => classicalLift (Deck (R₀).val) (R₀).val.property.2

def Pattern (γ : Fin k → Cycle (P₀)) : Prop :=
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  markedOrderedDescriptor (S₀) (l₀) D (code ∘ γ)

abbrev Family := {γ : Fin k → Cycle (P₀) // Pattern hg D γ}

def onMark (L : ℝ) (p : X₀) : ℝ≥0∞ := ∑' a : Family hg D, flag a.val L p

def orbit (L : ℝ) (Y : actualWPModuli g n (A₀)) : ℝ≥0∞ :=
  onMark hg D L (marking g n (A₀) Y)

theorem measurable_orbit (L : ℝ) : Measurable (orbit hg D L) := by
  have hm : Measurable (exists_marking g n hg (A₀) (hA₀)).choose :=
    (exists_marking g n hg (A₀) (hA₀)).choose_spec.1
  exact Measurable.tsum (fun a : Family hg D => (measurable_flag a.val L).comp hm)

theorem sameOrbit {R : CofiniteSurfaceGroup} {p : ℕ} {P : PeripheralSystem R.val p}
    {M : GeometricMarkingGroup P} (B : InversePrecompositionAction P (fun _ => 0) M)
    (H : Subgroup (MappingClass P M)) (t : MarkedClass P (fun _ => 0) → ℝ≥0∞)
    (hi : ∀ r : H, ∀ x, t (BorderedWP.move P _ B r.val x) = t x)
    (q w : MarkedClass P (fun _ => 0))
    (he : forgetMarking P _ q = forgetMarking P _ w) :
    (∑' c : MappingClass P M ⧸ H, t (BorderedWP.move P _ B c.out⁻¹ q)) =
     ∑' c : MappingClass P M ⧸ H, t (BorderedWP.move P _ B c.out⁻¹ w) := by
  let _ := B.action
  obtain ⟨a, ha⟩ := (B.orbit_fibres w q).mp he.symm
  subst q
  exact TightMark.shift H t hi a w

theorem same {E : ReferencePants (R₀) (P₀) g} (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin k ↪ Fin (pantsDimension g n))
    (L : ℝ) (q p : X₀) (e : (π₀) q = (π₀) p) :
    TightPhysical.count hg Slices E C j L q = TightPhysical.count hg Slices E C j L p :=
  sameOrbit (B₀)
    (referenceOrderedTupleStabilizer (M₀) (fun i => (E.axis (j i)).deck))
    (TightParent.weight C j L) (TightParent.invariant C j (B₀) L) q p e

set_option maxHeartbeats 1500000 in
-- The descriptor and the axis count use the identical reference group.
theorem cover {E : ReferencePants (R₀) (P₀) g} (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin k ↪ Fin (pantsDimension g n))
    (hiso :
    let _ : DiscreteTopology (l₀).group :=
      classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
    let _ : IsCancelSMul (l₀).group ℍ :=
      classicalLift_free (Deck (R₀).val) (R₀).val.property.2
    Nonempty ((CuspAdapted.diagram (l₀) (P₀) (E.axis ∘ j)
      (CuspAdapted.simple E j)).Isomorphism D)) (L : ℝ) (p : X₀) :
    onMark hg D L p ≤ TightPhysical.count hg Slices E C j L p := by
  classical
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  obtain ⟨I⟩ := hiso
  let H := referenceOrderedTupleStabilizer (M₀) (fun i => (E.axis (j i)).deck)
  let U := MappingClass (P₀) (M₀) ⧸ H
  let v := fun i => referenceWordClass (E.axis (j i)).deck
  have he (a : Family hg D) : ∃ c : U, c.out • v = code ∘ a.val := by
    apply TightMark.coset (E := E) (M := M₀) j a.val
    exact (marked_ordered_descriptor_iff_orbit W₀ (S₀) (l₀) (E.axis ∘ j)
      (CuspAdapted.simple E j) D I _).mp a.property
  choose f hf using he
  have hi : Injective f := by
    intro a b h
    apply Subtype.ext
    funext i
    apply TightMark.injective
    exact congrFun ((hf a).symm.trans (by rw [h, hf])) i
  let t : U → ℝ≥0∞ := fun c =>
    TightParent.weight C j L (BorderedWP.move (P₀) _ (B₀) c.out⁻¹ p)
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hi t)
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases hw : Minima p L a.val
  · rw [flag, indicator_of_mem hw]
    exact (TightMark.one C j (B₀) p L a.val hw (f a) (hf a)).symm.le
  rw [flag, indicator_of_notMem hw]
  exact zero_le

set_option maxHeartbeats 2600000 in
-- Use the same measurable section as the protected cycle geometry.
include hs in
theorem bound (i₀ : Fin k) (hc : D.ConnectedWithin Finset.univ)
    (he : (∑ c, D.genus c) + k + 1 = g + D.components) (L : ℝ) :
    (∫⁻ X, orbit hg D L X ∂actualWPModuliMeasure g n (A₀)) ≤
      TightRawIntegral.contribution D L := by
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  obtain ⟨S, hS⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  obtain ⟨E, C, j, hi, hC⟩ := TightPhysical.bound hg S D hs
    (fun a b c u v => (hS a b c u v).2) i₀ hc he (l₀)
  refine hC L _ (measurable_orbit hg D L) ?_
  intro p
  let Y := (actualWPStableModuliEquiv g n (A₀) hg (hA₀)).symm ((π₀) p)
  let q := marking g n (A₀) Y
  have e : (π₀) q = (π₀) p :=
    ((exists_marking g n hg (A₀) (hA₀)).choose_spec.2 Y).trans
      ((actualWPStableModuliEquiv g n (A₀) hg (hA₀)).apply_symm_apply _)
  exact (TightSurvey.cover hg S D C j hi L q).trans_eq
    (TightSurvey.same hg S C j L q p e)

end WP.V5.GenuineChildCut.TightSurvey
end

/-! The ordered native descriptor of distinct essential capped classes
automatically has positive stable complexity on every side after
all free cusps have been filled. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightPattern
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
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

open WP.Critical WP.Critical.CutGraphData TightChildPieces
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable {g n k : ℕ} (hg : Stable g n) (Slices : ClassicalBorderedSlices W₀)
    (D : MulticurveCutData n k) (hs : ∀ c, Stable (D.genus c) (degree D c))

local notation "S₀" => (W₀).typeData g n hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g n hg
local notation "A₀" => fun _ : Fin n => (0 : ℝ)
local notation "hA₀" => (fun _ : Fin n => (le_refl (0 : ℝ)))
local notation "X₀" => MarkedClass (P₀) (A₀)
local notation "M₀" => (S₀).markingGroup
local notation "B₀" => (N₀).family.action (A₀) (hA₀)
local notation "ν₀" => (N₀).family.measure (A₀) (hA₀)
local notation "π₀" => forgetMarking (P₀) (A₀)
local notation "K₀" c:max => (W₀).typeData _ _ (TightChildPieces.stable D hs c)
local notation "Q₀" c:max => (K₀ c).referencePeripheral

open TightMark

open TightSurvey WP.TightSeparating
local notation "l₀" => classicalLift (Deck (R₀).val) (R₀).val.property.2
local notation "T₀" => actualCanonicalWPMulticurveTopology
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

def Essential {R : CofiniteSurfaceGroup} {n k : ℕ} {P : PeripheralSystem R.val n}
    (γ : Fin k → Cycle P) : Prop :=
  (∀ i, CuspDefect.projection P 0 (γ i).val ≠ word P 0 1) ∧
    Injective (fun i => CuspDefect.projection P 0 (γ i).val)

variable {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}

lemma caps (a : PeripheralRelabelling P 1) (b c : Deck R.val)
    (h : word P 0 b = word P 0 c) :
    word P 0 (a.deck b) = word P 0 (a.deck c) := by
  apply CuspTransfer.descend a.deck.toMonoidHom 0 0
    (a := referenceUnorientedWord b) (b := referenceUnorientedWord c) _ h
  intro i hi
  have he : word P 0 (a.deck (P.generator i)) = word P 0 (P.generator i) :=
    Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm (a.peripheral i)))
  exact he.trans ((word_one P 0 _).mpr (Subgroup.subset_normalClosure ⟨i, hi, rfl⟩))

lemma transport {M : GeometricMarkingGroup P} (u : Fin k → PSLAxis R.val)
    (hu : IsSimpleCut R.val u) (γ : Fin k → Cycle P) (hh : Essential γ)
    (ho : code ∘ γ ∈ MulAction.orbit (MappingClass P M)
      (fun i => referenceWordClass (u i).deck)) :
    (∀ i, word P 0 (u i).deck ≠ word P 0 1) ∧
      Injective (fun i => word P 0 (u i).deck) := by
  obtain ⟨v, hv⟩ := ho
  let _ := M.inner_normal
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective v
  have hm : mappingClassOf P M f = v := hf
  rw [← hm] at hv
  have ha := (M.geometric_mem f.val).mp f.property
  obtain ⟨F, hF, hE⟩ := ha.2
  let a : PeripheralRelabelling P 1 :=
    { deck := f.val
      peripheral := fun i => by
        obtain ⟨b, hb⟩ := ha.1 i
        exact ⟨b, Or.inl hb⟩
      lift := F
      lift_isotopy := hF
      lift_equivariant := hE }
  have hcap (i) : CuspDefect.projection P 0 (γ i).val = word P 0 (a.deck (u i).deck) := by
    have hb : CuspTransfer.move a (cycle P ⟨u i, hu.1 i⟩) = γ i :=
      TightMark.injective (congrFun hv i)
    rw [← hb]
    rfl
  constructor
  · intro i he
    have h := caps a _ _ he
    rw [map_one] at h
    exact hh.1 i ((hcap i).trans h)
  intro i j he
  exact hh.2 ((hcap i).trans ((caps a _ _ he).trans (hcap j).symm))

set_option maxHeartbeats 3500000 in
-- The original ordinary labelled cut supplies both the dual graph and the child maps.
set_option maxRecDepth 7000 in
-- Compare the ordered axes before passing to the filled classes.
theorem eligible (o : (T₀).Orbit g n k) (γ : Fin k → Cycle (P₀))
    (hh : Essential γ) (hq : 2 ≤ ((T₀).cut o).components)
    (hp : Pattern hg ((T₀).cut o) γ) :
    o ∈ RawCuts.selected (T₀) g n k := by
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  let D := (T₀).cut o
  let st := (T₀).cut_stable o
  have hc := (T₀).cut_connected o
  refine (RawCuts.mem_selected (T₀) o).mpr ⟨hq, ?_⟩
  intro c
  obtain ⟨s, _⟩ := TightStable.outbound D c hc hq
  obtain ⟨S, _⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  let b : LengthFace n {r | (A₀) r = 0} :=
    ⟨(A₀), fun _ => ⟨fun h => h, fun h => (h rfl).elim⟩⟩
  obtain ⟨E, C, j, F, ι, hSide, hCut, _⟩ :=
    TightUnfold.disintegration W₀ S D st hg s.val.1 hc ((T₀).cut_euler o) (l₀) b
  have hi : Nonempty ((CuspAdapted.diagram (l₀) (P₀) (E.axis ∘ j)
      (CuspAdapted.simple E j)).Isomorphism D) := by
    rw [CuspAdapted.diagram_eq]
    exact hCut
  obtain ⟨I⟩ := hi
  have hor := (marked_ordered_descriptor_iff_orbit W₀ (S₀) (l₀) (E.axis ∘ j)
    (CuspAdapted.simple E j) D I _).mp hp
  obtain ⟨hn, ht⟩ := transport (E.axis ∘ j) (CuspAdapted.simple E j) γ hh hor
  let T := (W₀).typeData _ _ (st c)
  exact TightStable.stable D c (E.axis ∘ j) T.referencePeripheral (ι c) (hSide c)
    hc hq T.pants hn ht

def Disconnects (γ : Fin k → Cycle (P₀)) : Prop :=
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  ∃ (u : Fin k → PSLAxis (R₀).val) (hu : IsSimpleCut (R₀).val u),
    (∀ i, referenceWordClass (u i).deck = code (γ i)) ∧
    2 ≤ (CuspAdapted.diagram (l₀) (P₀) u hu).components

set_option maxHeartbeats 1300000 in
-- The native diagram retains all cusp labels and the exact Euler characteristic.
theorem select (γ : Fin k → Cycle (P₀)) (hh : Essential γ) (hd : Disconnects hg γ) :
    ∃ o ∈ RawCuts.selected (T₀) g n k, Pattern hg ((T₀).cut o) γ := by
  let l := l₀
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  obtain ⟨u, hu, hw, hq⟩ := hd
  let A := CuspAdapted.diagram l (P₀) u hu
  let H := prescribedNativeTuple_simple_disjoint (R₀).val l u hu
  let κ := prescribedNativeTuple (R₀).val l u
  let hf := actual_reference_native_finite_area (R₀) l
  let β := peripheralCuspClassEquiv (R₀).val l (P₀)
  have st (c) : Stable (A.genus c) (A.boundaryCount c) :=
    native_marked_vertex_stable l.group κ H.1 H.2.1 H.2.2 hf β c
  have hc := cut_connected l.group κ H.1 H.2.1 H.2.2 hf β
  have ht := actual_reference_geometricGenus (R₀) l hf (P₀) (S₀).pants
  have he := cut_euler l.group κ H.1 H.2.1 H.2.2 hf β
  rw [CompleteFiniteType.completeBorderedGeometry_genus, ht] at he
  obtain ⟨o, ⟨I⟩⟩ := (T₀).cut_realizes A st hc he
  have hp : Pattern hg ((T₀).cut o) γ := ⟨u, hu, hw, ⟨I⟩⟩
  have hQ : 2 ≤ ((T₀).cut o).components := by
    have eq : A.components = ((T₀).cut o).components := by
      simpa only [Fintype.card_fin] using Fintype.card_congr I.vertexEquiv
    exact le_trans hq eq.le
  exact ⟨o, eligible hg o γ hh hQ hp, hp⟩

end WP.V5.GenuineChildCut.TightPattern
end

/-! Integrating the actual count of all strict, simple capped minima
on ordered mutually disjoint axes on the original marked surface
whose full complement is disconnected. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightSpace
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
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

open WP.Critical WP.Critical.CutGraphData TightChildPieces
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable {g n k : ℕ} (hg : Stable g n) (Slices : ClassicalBorderedSlices W₀)
    (D : MulticurveCutData n k) (hs : ∀ c, Stable (D.genus c) (degree D c))

local notation "S₀" => (W₀).typeData g n hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g n hg
local notation "A₀" => fun _ : Fin n => (0 : ℝ)
local notation "hA₀" => (fun _ : Fin n => (le_refl (0 : ℝ)))
local notation "X₀" => MarkedClass (P₀) (A₀)
local notation "M₀" => (S₀).markingGroup
local notation "B₀" => (N₀).family.action (A₀) (hA₀)
local notation "ν₀" => (N₀).family.measure (A₀) (hA₀)
local notation "π₀" => forgetMarking (P₀) (A₀)
local notation "K₀" c:max => (W₀).typeData _ _ (TightChildPieces.stable D hs c)
local notation "Q₀" c:max => (K₀ c).referencePeripheral

open TightMark

open TightSurvey WP.TightSeparating
local notation "l₀" => classicalLift (Deck (R₀).val) (R₀).val.property.2
local notation "T₀" => actualCanonicalWPMulticurveTopology
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

open TightPattern Filter WP.TightConnected
open scoped _root_.Topology

abbrev Surface (g n : ℕ) := actualWPModuli g n (fun _ => 0)
abbrev Cuts (k : ℕ) :=
  {γ : Fin k → Cycle (P₀) // Essential γ ∧ Disconnects hg γ}

def minima (k : ℕ) (L : ℝ) (Y : Surface g n) : ℝ≥0∞ :=
  ∑' a : Cuts hg k, flag a.val L (marking g n (A₀) Y)

def count (g n k : ℕ) (L : ℝ) (Y : Surface g n) : ℝ≥0∞ :=
  minima (wpSlice_admissible Y).1 k L Y

def envelope (k : ℕ) (L : ℝ) (Y : Surface g n) : ℝ≥0∞ :=
  ∑ o ∈ RawCuts.selected (T₀) g n k, TightSurvey.orbit hg ((T₀).cut o) L Y

theorem measurable_count (g n k : ℕ) (L : ℝ) : Measurable (count g n k L) := by
  by_cases h : Stable g n
  · have hm : Measurable (exists_marking g n h (fun _ => 0) (fun _ => le_rfl)).choose :=
      (exists_marking g n h (fun _ => 0) (fun _ => le_rfl)).choose_spec.1
    change Measurable (minima h k L)
    exact Measurable.tsum (fun a : Cuts h k => (measurable_flag a.val L).comp hm)
  let _ : IsEmpty (Surface g n) := ⟨fun Y => h (wpSlice_admissible Y).1⟩
  exact measurable_of_empty _

theorem lower (L : ℝ) (Y : Surface g n) :
    count g n k L Y ≤ envelope hg k L Y := by
  classical
  have hor (a : Cuts hg k) := TightPattern.select hg a.val a.property.1 a.property.2
  choose f hf hm using hor
  let J := Σ o : ↥(RawCuts.selected (T₀) g n k), Family hg ((T₀).cut o.val)
  let e : Cuts hg k → J := fun a => ⟨⟨f a, hf a⟩, ⟨a.val, hm a⟩⟩
  have hi : Injective e := fun _ _ h => Subtype.ext (congrArg (fun t : J => t.2.val) h)
  let F : J → ℝ≥0∞ := fun t => flag t.2.val L (marking g n (A₀) Y)
  have h := ENNReal.tsum_comp_le_tsum_of_injective hi F
  rw [ENNReal.tsum_sigma'] at h
  refine h.trans_eq ?_
  exact Finset.tsum_subtype (RawCuts.selected (T₀) g n k)
    (fun o => TightSurvey.orbit hg ((T₀).cut o) L Y)

theorem integral (k : ℕ) (L : ℝ) :
    (∫⁻ Y, envelope hg k L Y ∂actualWPModuliMeasure g n (A₀)) ≤
      TightRawIntegral.total (T₀) g n k L := by
  classical
  unfold envelope
  rw [lintegral_finsetSum _ (fun o _ => measurable_orbit hg ((T₀).cut o) L)]
  apply Finset.sum_le_sum
  intro o ho
  have h := (RawCuts.mem_selected (T₀) o).mp ho
  cases k with
  | zero => simp only [RawCuts.selected_zero, Finset.notMem_empty] at ho
  | succ k =>
    exact TightSurvey.bound hg _ h.2 0 ((T₀).cut_connected o) ((T₀).cut_euler o) L

theorem normalized (g : ℕ) (h : 2 ≤ g) (n k : ℕ) (L : ℝ) :
    (∫⁻ Y, count g n k L Y ∂wpProbability jointGeometry g n) ≤
      TightRawIntegral.normalized (T₀) g n k L := by
  have st : Stable g n := by unfold Stable; omega
  have hm : jointGeometry.wpMeasure g n (fun _ => 0) univ =
      ENNReal.ofReal (cuspVolume jointGeometry g n) :=
    (ENNReal.ofReal_toReal (jointGeometry.finite_volume g n _ st (by simp))).symm
  rw [wpProbability, lintegral_smul_measure, smul_eq_mul, hm]
  exact mul_le_mul' le_rfl ((lintegral_mono (lower (k := k) st L)).trans (integral st k L))

theorem rate (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      (∫⁻ Y, count g n k (L / tightScale ((n : ℝ) / (g : ℝ))) Y
        ∂wpProbability jointGeometry g n) ≤ ENNReal.ofReal (C / (g : ℝ)) := by
  obtain ⟨C, hC, N, h⟩ := TightRawIntegral.uniform_rate (T₀) k L hL
  exact ⟨C, hC, max N 2, fun g hg n =>
    (normalized g (by omega) n k _).trans (h g (by omega) n)⟩

theorem source_scales (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    (∀ ε : ℝ, 0 < ε → ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ, 2 ≤ n →
      (∫⁻ Y, count g n k (L / tightParameterScale (inverseY (connectedSaddle g n))) Y
        ∂wpProbability jointGeometry g n) ≤ ENNReal.ofReal ε) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 < c →
      Tendsto (fun g : ℕ => ∫⁻ Y, count g n k
        (L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2)))) Y
          ∂wpProbability jointGeometry g n) atTop (𝓝 0)) :=
  TightRawScales.source_scales (T₀) k
    (fun g n U => ∫⁻ Y, count g n k U Y ∂wpProbability jointGeometry g n)
    (fun g hg n => normalized g hg n k) L hL

end WP.V5.GenuineChildCut.TightSpace
end

/-! The original tightness test against all unoriented words,
including nonsimple words and proper powers, on the actual
marked WP slice. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightNative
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
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

open WP.Critical WP.Critical.CutGraphData TightChildPieces
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable {g n k : ℕ} (hg : Stable g n) (Slices : ClassicalBorderedSlices W₀)
    (D : MulticurveCutData n k) (hs : ∀ c, Stable (D.genus c) (degree D c))

local notation "S₀" => (W₀).typeData g n hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g n hg
local notation "A₀" => fun _ : Fin n => (0 : ℝ)
local notation "hA₀" => (fun _ : Fin n => (le_refl (0 : ℝ)))
local notation "X₀" => MarkedClass (P₀) (A₀)
local notation "M₀" => (S₀).markingGroup
local notation "B₀" => (N₀).family.action (A₀) (hA₀)
local notation "ν₀" => (N₀).family.measure (A₀) (hA₀)
local notation "π₀" => forgetMarking (P₀) (A₀)
local notation "K₀" c:max => (W₀).typeData _ _ (TightChildPieces.stable D hs c)
local notation "Q₀" c:max => (K₀ c).referencePeripheral

open TightMark

open TightSurvey WP.TightSeparating
local notation "l₀" => classicalLift (Deck (R₀).val) (R₀).val.property.2
local notation "T₀" => actualCanonicalWPMulticurveTopology
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

open TightPattern Filter WP.TightConnected
open scoped _root_.Topology

variable {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}

def length (q : MarkedClass P (fun _ => 0)) (w : ReferenceUnorientedWord R) : ℝ :=
  let b := (Quot.exists_rep w).choose
  referenceCutLength b (markedToReferenceCutCover b q)

theorem physical (ρ : MarkedRepresentation P (fun _ => 0)) (b : Deck R.val) :
    length (toMarkedClass ρ) (referenceUnorientedWord b) = physicalLength (ρ.val.hom b) := by
  let d := (Quot.exists_rep (referenceUnorientedWord b)).choose
  have hd : referenceUnorientedWord d = referenceUnorientedWord b :=
    (Quot.exists_rep (referenceUnorientedWord b)).choose_spec
  change referenceWordLength ρ (referenceUnorientedWord d) = _
  rw [hd, referenceWordLength_mk]

theorem measurable_length (w : ReferenceUnorientedWord R) :
    Measurable (fun q : MarkedClass P (fun _ => 0) => length q w) := by
  let b := (Quot.exists_rep w).choose
  exact (referenceCutLength_measurable b).comp
    (isQuotientMap_markedToReferenceCutCover b).continuous.measurable

def Tight (q : MarkedClass P (fun _ => 0)) (c : Cycle P) : Prop :=
  CuspDefect.projection P 0 c.val ≠ word P 0 1 ∧
  ∀ w : ReferenceUnorientedWord R,
    CuspDefect.projection P 0 w = CuspDefect.projection P 0 c.val →
      length q w ≤ cycleLength q c → w = c.val

lemma interior (c : Cycle P) (hn : CuspDefect.projection P 0 c.val ≠ word P 0 1) :
    ¬ ∃ i, boundary P i = c := by
  rintro ⟨i, rfl⟩
  exact hn ((word_one P 0 _).mpr
    (Subgroup.subset_normalClosure ⟨i, Nat.zero_le _, rfl⟩))

lemma measurable_tight (c : Cycle P) :
    MeasurableSet {q : MarkedClass P (fun _ => 0) | Tight q c} := by
  classical
  let _ : Countable (ReferenceUnorientedWord R) :=
    (show Surjective (referenceUnorientedWord (R := R)) from Quot.mk_surjective).countable
  by_cases hn : CuspDefect.projection P 0 c.val = word P 0 1
  · simp [Tight, hn]
  simp only [Tight, hn, not_false_eq_true, true_and, ne_eq]
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun w => ?_
  by_cases hw : w = c.val
  · simp [hw]
  by_cases he : CuspDefect.projection P 0 w = CuspDefect.projection P 0 c.val
  · simp only [he, true_implies, hw, imp_false, not_le]
    exact measurableSet_lt (measurable_cycleLength c) (measurable_length w)
  · simp [he]

def test (q : MarkedClass P (fun _ => 0)) (L : ℝ) (γ : Fin k → Cycle P) : Prop :=
  ∀ i, Tight q (γ i) ∧ cycleLength q (γ i) ≤ L

def weight (γ : Fin k → Cycle P) (L : ℝ) : MarkedClass P (fun _ => 0) → ℝ≥0∞ :=
  {q | test q L γ}.indicator (fun _ => 1)

lemma measurable_weight (γ : Fin k → Cycle P) (L : ℝ) : Measurable (weight γ L) := by
  apply measurable_const.indicator
  unfold test
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_tight (γ i)).inter
    (measurableSet_le (measurable_cycleLength (γ i)) measurable_const)

lemma minima (q : MarkedClass P (fun _ => 0)) (L : ℝ) (γ : Fin k → Cycle P)
    (ht : test q L γ) : Minima q L γ := by
  intro i
  refine ⟨(ht i).2, ?_⟩
  intro c hc hne he
  apply lt_of_not_ge
  intro h
  rw [cycleLength, dite_eq_right hc] at h
  exact hne (Subtype.ext ((ht i).1.2 c.val he h))

lemma essential (q : MarkedClass P (fun _ => 0)) (L : ℝ) (γ : Fin k → Cycle P)
    (hi : Injective γ) (hn : ∀ i, CuspDefect.projection P 0 (γ i).val ≠ word P 0 1)
    (h : Minima q L γ) : Essential γ := by
  refine ⟨hn, ?_⟩
  intro i j he
  by_contra hne
  have h₁ := (h i).2 _ (interior _ (hn j)) (hi.ne (Ne.symm hne)) he.symm
  have h₂ := (h j).2 _ (interior _ (hn i)) (hi.ne hne) he
  exact (lt_asymm h₁ h₂)

abbrev Tuples (k : ℕ) :=
  {γ : Fin k → Cycle (P₀) // Injective γ ∧ Disconnects hg γ}

def count (g n k : ℕ) (L : ℝ) (Y : TightSpace.Surface g n) : ℝ≥0∞ :=
  ∑' a : Tuples (wpSlice_admissible Y).1 k, weight a.val L (marking g n (fun _ => 0) Y)

theorem measurable_count (g n k : ℕ) (L : ℝ) : Measurable (count g n k L) := by
  by_cases h : Stable g n
  · have hm : Measurable (exists_marking g n h (fun _ => 0) (fun _ => le_rfl)).choose :=
      (exists_marking g n h (fun _ => 0) (fun _ => le_rfl)).choose_spec.1
    change Measurable (fun Y : TightSpace.Surface g n =>
      ∑' a : Tuples h k, weight a.val L (marking g n (fun _ => 0) Y))
    apply Measurable.tsum
    exact fun a => (measurable_weight a.val L).comp hm
  let _ : IsEmpty (TightSpace.Surface g n) := ⟨fun Y => h (wpSlice_admissible Y).1⟩
  exact measurable_of_empty _

theorem lower (g n k : ℕ) (L : ℝ) (Y : TightSpace.Surface g n) :
    count g n k L Y ≤ TightSpace.count g n k L Y := by
  classical
  let h := (wpSlice_admissible Y).1
  let q := marking g n (fun _ => 0) Y
  let S := {a : Tuples h k | test q L a.val}
  let e : S → TightSpace.Cuts h k := fun a => ⟨a.val.val,
    essential q L _ a.val.property.1 (fun i => (a.property i).1.1)
      (minima q L _ a.property), a.val.property.2⟩
  have hi : Injective e := by
    intro a b he
    have hu : (e a).val = (e b).val := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext hu)
  let f : TightSpace.Cuts h k → ℝ≥0∞ := fun a => flag a.val L q
  have he : count g n k L Y = ∑' a : S, weight a.val.val L q := by
    refine (tsum_subtype_eq_of_support_subset ?_).symm
    intro a ha
    by_contra hn
    exact ha (indicator_of_notMem (show ¬ test q L a.val from hn) _)
  rw [he]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hi f)
  refine ENNReal.tsum_le_tsum fun a => ?_
  change weight a.val.val L q ≤ flag a.val.val L q
  have ha : test q L a.val.val := a.property
  rw [weight, flag, indicator_of_mem ha, indicator_of_mem (minima q L _ ha)]

theorem normalized (g : ℕ) (h : 2 ≤ g) (n k : ℕ) (L : ℝ) :
    (∫⁻ Y, count g n k L Y ∂wpProbability jointGeometry g n) ≤
      TightRawIntegral.normalized (T₀) g n k L :=
  (lintegral_mono (lower g n k L)).trans (TightSpace.normalized g h n k L)

theorem rate (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      (∫⁻ Y, count g n k (L / tightScale ((n : ℝ) / (g : ℝ))) Y
        ∂wpProbability jointGeometry g n) ≤ ENNReal.ofReal (C / (g : ℝ)) := by
  obtain ⟨C, hC, N, h⟩ := TightSpace.rate k L hL
  exact ⟨C, hC, N, fun g hg n =>
    (lintegral_mono (lower g n k _)).trans (h g hg n)⟩

theorem source_scales (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    (∀ ε : ℝ, 0 < ε → ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ, 2 ≤ n →
      (∫⁻ Y, count g n k (L / tightParameterScale (inverseY (connectedSaddle g n))) Y
        ∂wpProbability jointGeometry g n) ≤ ENNReal.ofReal ε) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 < c →
      Tendsto (fun g : ℕ => ∫⁻ Y, count g n k
        (L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2)))) Y
          ∂wpProbability jointGeometry g n) atTop (𝓝 0)) :=
  TightRawScales.source_scales (T₀) k
    (fun g n U => ∫⁻ Y, count g n k U Y ∂wpProbability jointGeometry g n)
    (fun g hg n => normalized g hg n k) L hL

end WP.V5.GenuineChildCut.TightNative
end
