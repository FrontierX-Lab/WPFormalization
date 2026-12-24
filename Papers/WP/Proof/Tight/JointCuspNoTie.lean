import Papers.WP.Proof.Tight.JointCuspMeasured
import Papers.WP.Proof.Tight.JointCuspStays
import Papers.WP.Proof.Tight.JointCuspSeparation

/-! A separating cuff has a unique length in its marking orbit almost everywhere.
This is proved for the actual mixed-face marked measure, including charts
whose auxiliary twist choices were made independently. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspNoTie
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
local notation "K" => MappingClass P M
local notation "H" => referenceOrderedTupleStabilizer M (fun _ : Fin 1 => (E.axis i).deck)
local notation "W" => referenceWordClass (E.axis i).deck

def Clear (x : X) : Prop :=
  ∀ k : K, radius C i (BorderedWP.move P L B k⁻¹ x) = radius C i x → k • (W) = (W)

lemma coset (k m : K) :
    QuotientGroup.mk (s := H) k = QuotientGroup.mk m ↔ k • (W) = m • (W) := by
  rw [QuotientGroup.eq]
  change ((k⁻¹ * m) • (fun _ : Fin 1 => (W)) = (fun _ => (W))) ↔ _
  rw [mul_smul, inv_smul_eq_iff]
  exact ⟨fun h => (congrFun h 0).symm, fun h => funext fun _ => h.symm⟩

lemma unique (x : X) (h : Clear C B i x) : CuspChoice.Unique C B i x := by
  obtain ⟨c, hc⟩ := has_self C B i x
  refine ⟨c, hc, fun d hd => ?_⟩
  have he := (coset (E := E) (M := M) i d.out c.out).mpr
    ((h d.out hd).trans (h c.out hc).symm)
  exact (Quotient.out_eq d).symm.trans (he.trans (Quotient.out_eq c))

lemma of_cosets (x : X)
    (h : ∀ c : K ⧸ H, radius C i (move (E := E) B i c x) = radius C i x →
      c.out • (W) = (W)) :
    Clear C B i x := by
  intro k hk
  let c : K ⧸ H := QuotientGroup.mk k
  have he : c.out • (W) = k • (W) :=
    (coset (E := E) (M := M) i c.out k).mp (Quotient.out_eq c)
  have hr : c.out⁻¹ * k ∈ H := QuotientGroup.eq.mp (Quotient.out_eq c)
  rw [← he]
  apply h c
  have h₁ := positive_cuff_length_invariant C B i ⟨_, hr⟩ (BorderedWP.move P L B k⁻¹ x)
  let _ := B.action
  change radius C i ((c.out⁻¹ * k) • (k⁻¹ • x)) =
    radius C i (BorderedWP.move P L B k⁻¹ x) at h₁
  rw [← mul_smul, mul_assoc, mul_inv_cancel, mul_one] at h₁
  exact h₁.trans hk

lemma transport {D : ReferencePants R P g} (C' : MeasurablePhysicalFNCoordinates D L)
    (j : Fin (pantsDimension g n)) (q : K) (hq : q • (W) = referenceWordClass (D.axis j).deck)
    (x : X) (h : Clear C' B j (BorderedWP.move P L B q x)) :
    Clear C B i x := by
  let _ := B.action
  have ht (y : X) : radius C' j (q • y) = radius C i y := by
    obtain ⟨ρ, rfl⟩ := Quot.exists_rep y
    exact (CuspMeasured.translate C' B j q _ hq ρ).trans (C.actualLength ρ i).symm
  intro k hk
  have he : (q * k * q⁻¹) • referenceWordClass (D.axis j).deck =
      referenceWordClass (D.axis j).deck := by
    apply h
    change radius C' j ((q * k * q⁻¹)⁻¹ • (q • x)) = radius C' j (q • x)
    rw [← mul_smul, show (q * k * q⁻¹)⁻¹ * q = q * k⁻¹ by group, mul_smul, ht, ht]
    exact hk
  rw [← hq, mul_smul, inv_smul_smul, mul_smul] at he
  simpa only [inv_smul_smul] using congrArg (fun w : ReferenceWordClass R.val => q⁻¹ • w) he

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

set_option maxHeartbeats 2000000 in
-- Distinguish all coset representatives in a measured chart.
theorem measured (l : SL2Lift (Deck (R₀).val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E L)
    (i : Fin (pantsDimension g n))
    (hC : C.measure = (μ₀)) (hS : SeparatingPresentation.{0} (E.sides i)) :
    ∀ᵐ x ∂(μ₀), Clear C (B₀) i x := by
  let M := (M₀)
  let B := (B₀)
  let O := (N₀).family.charts L hL
  let K := MappingClass (P₀) M
  let H := referenceOrderedTupleStabilizer M (fun _ : Fin 1 => (E.axis i).deck)
  let w := referenceWordClass (E.axis i).deck
  let _ : Countable K := (S₀).sourceMarkingGroup_countable
  let _ : Countable (K ⧸ H) := (QuotientGroup.mk_surjective (s := H)).countable
  suffices h : ∀ᵐ x ∂(μ₀), ∀ c : K ⧸ H,
      radius C i (move (E := E) B i c x) = radius C i x → c.out • w = w from
    h.mono fun x hx => of_cosets C B i x hx
  apply ae_all_iff.mpr
  intro c
  let _ := M.inner_normal
  obtain ⟨d, hd⟩ := QuotientGroup.mk_surjective c.out
  have he : mappingClassOf (P₀) M d = c.out := hd
  by_cases hc : CuspCrossing.Crosses (E.axis i) (E.sides i) (d.val (E.axis i).deck)
  · have h := CuspTie.distinct C B i l hS c d he hc (O.marked_invariant c.out⁻¹).measurable
    rw [hC] at h
    exact h.mono fun _ hx hx' => (hx hx'.symm).elim
  obtain ⟨D, hD⟩ := exists_actual_geometric_marking_pants_image l E d.val
    ((M.geometric_mem d.val).mp d.property)
  rw [← hD i] at hc
  rcases CuspStays.dichotomy l E i (D.axis i) hc with h | h
  · have hp := CuspMeasured.disjoint hs Slices L hL l (E.axis i) (D.axis i)
      (E.simple i) (D.simple i) h
    filter_upwards [hp] with x hx
    intro hx'
    obtain ⟨ρ, hρ⟩ := Quot.exists_rep x
    apply (hx ρ hρ _).elim
    have hx₀ : BorderedWP.toMarkedClass ρ = x := hρ
    rw [← hx₀, CuspTie.read_length C B i c d he] at hx'
    rw [hD]
    exact (C.actualLength ρ i).symm.trans hx'.symm
  apply Filter.Eventually.of_forall
  intro x _
  rw [← he]
  change referenceWordClass (d.val (E.axis i).deck) = referenceWordClass (E.axis i).deck
  rw [← hD]
  exact ((referenceWordClass_eq_iff _ _).mpr h).symm

set_option maxHeartbeats 1800000 in
-- Re-mark the physical cuff into a chart with the correct measure.
theorem almost_everywhere (l : SL2Lift (Deck (R₀).val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E L)
    (j : Fin 1 ↪ Fin (pantsDimension g n))
    {D : MulticurveCutData n 1} (hD : D.components = 2)
    (hCut :
      let T := actualReferencePantsCut (R₀) l (P₀) E
      let a := T.classes ∘ j
      Nonempty ((cutData l.group a (T.injective.comp j.injective)
        (fun r => T.simple (j r)) (fun r s h => T.disjoint (j r) (j s) (j.injective.ne h))
        (actual_reference_native_finite_area (R₀) l)
        (peripheralCuspClassEquiv (R₀).val l (P₀))).Isomorphism D)) :
    ∀ᵐ x ∂(μ₀), CuspChoice.Unique C (B₀) (j 0) x := by
  obtain ⟨E', C', j', q, hC', ⟨e⟩, hq⟩ :=
    CuspAdapted.exists_chart hs Slices L hL l (E.axis ∘ j) (CuspAdapted.simple E j)
  have hA : Nonempty ((CuspAdapted.diagram l (P₀) (E.axis ∘ j)
      (CuspAdapted.simple E j)).Isomorphism D) := by
    rw [CuspAdapted.diagram_eq]
    exact hCut
  obtain ⟨e'⟩ := hA
  have hA' : Nonempty ((CuspAdapted.diagram l (P₀) (E'.axis ∘ j')
      (CuspAdapted.simple E' j')).Isomorphism D) := ⟨e.trans e'⟩
  rw [CuspAdapted.diagram_eq] at hA'
  have hS := CuspSeparation.presentation E' l j' hD hA'
  have h := measured hs Slices L hL l E' C' (j' 0) hC' hS
  have hq' := ((N₀).family.charts L hL).marked_invariant q
  rw [← hq'.map_eq] at h
  filter_upwards [ae_of_ae_map hq'.measurable.aemeasurable h] with x hx
  exact unique C (B₀) (j 0) x (transport C (B₀) (j 0) C' (j' 0) q (hq 0) x hx)

end WP.V5.GenuineChildCut.CuspNoTie
end
