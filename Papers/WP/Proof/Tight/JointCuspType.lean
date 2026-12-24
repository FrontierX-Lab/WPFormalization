import Papers.WP.Proof.Tight.JointCuspBounds
import Papers.WP.Proof.Tight.JointCuspStays

/-! Recognition of labelled candidates in the opposite direction.
The entire geometric orbit of the selected cuff has the same actual
planar side and the same free labels. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspType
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

open CuspPartition PantsLeaf

lemma of_isomorphism {B : MulticurveCutData nn 1} (I : B.Isomorphism (D)) :
    IsPartition B p (Fin.castAdd (k + 1) i) (Fin.natAdd p 0) ∧
      ∀ a : Fin k, a ∈ J ↔
        B.cuspVertex (Fin.natAdd p a.succ) = B.cuspVertex (Fin.castAdd (k + 1) i) := by
  obtain ⟨e, f, hg, hc, he⟩ := I.symm
  have h (t : Fin 2) : e t = B.edgeVertex (0, side (f 0) t) := he 0 t
  have hrev : (side (f 0) 0).rev = side (f 0) 1 := by
    cases ha : f 0 <;> rfl
  have hi : B.cuspVertex (Fin.castAdd (k + 1) i) = e 0 := by
    rw [← hc, outer_vertex, ite_eq_left rfl]
  constructor
  · refine ⟨side (f 0) 0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrev, ← h, ← h]
      exact e.injective.ne (by decide : (0 : Fin 2) ≠ 1)
    · rw [← h]
      exact hg 0
    · exact hi.trans (h 0)
    · rw [← hc, distinguished, h]
    intro a ha
    rw [← h, ← hc, e.injective.eq_iff] at ha
    induction a using Fin.addCases with
    | left j =>
      rw [outer_vertex] at ha
      by_cases heq : j = i
      · exact Or.inl (congrArg (Fin.castAdd (k + 1)) heq)
      rw [ite_eq_right heq] at ha
      exact ((by decide : (1 : Fin 2) ≠ 0) ha).elim
    | right j => exact Or.inr (Nat.le_add_right _ _)
  intro a
  rw [hi, ← hc, e.injective.eq_iff, free_vertex]
  by_cases ha : a ∈ J <;> simp [ha]

section Native

variable {R : CofiniteSurfaceGroup} {n r : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

theorem marking (a b : Fin r → PSLAxis R.val)
    (ha : IsSimpleCut R.val a) (hb : IsSimpleCut R.val b)
    (f : MulAut (Deck R.val)) (hf : GeometricMarkingChange P f)
    (hWord : ∀ t, (b t).deck = f (a t).deck) :
    Nonempty ((CuspAdapted.diagram l P a ha).Isomorphism
      (CuspAdapted.diagram l P b hb)) := by
  obtain ⟨F, hF, hAct⟩ := hf.2
  let hArea := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  have hCusp (j : Fin n) : ∃ (p q : primitiveParabolics l.group) (d : Deck R.val),
      β j = Quotient.mk (parabolicCuspSetoid l.group) p ∧
      β j = Quotient.mk (parabolicCuspSetoid l.group) q ∧
      IsParabolicPSL (l.equivalence p.val : PSL2) ∧
      f (l.equivalence p.val) = d*l.equivalence q.val*d⁻¹ := by
    obtain ⟨d,hd⟩ := hf.1 j
    let p := peripheralPrimitive R.val l P j
    refine ⟨p,p,d,rfl,rfl,?_,?_⟩
    · change IsParabolicPSL (l.equivalence (peripheralLift R.val l P j) : PSL2)
      rw [peripheralLift_project]
      exact P.parabolic j
    · change f (l.equivalence (peripheralLift R.val l P j)) =
        d*l.equivalence (peripheralLift R.val l P j)*d⁻¹
      simpa only [peripheralLift_project] using hd
  exact nonempty_original_native_cut_isomorphism_of_marking R.val R.val a b ha hb l l
    hArea hArea β β f hWord R.property.2 F hF hAct hCusp

end Native

local notation "M₀" => (S₀).markingGroup
set_option maxHeartbeats 1800000 in
-- The cut descriptor of a transported simple axis keeps its labelled planar side.
theorem iff_orbit (E : ReferencePants (R₀) (P₀) g) (j : Fin 1 ↪ Fin (pantsDimension g nn))
    (hJ : CuspBounds.Labelled i J E j) (c : Cycle (P₀)) :
    CuspCells.candidate hs k (i, J) c ↔
      c.val ∈ ReferenceWordOrbit (M₀) (E.axis (j 0)).deck := by
  let M := (M₀)
  let l := classicalLift (Deck (R₀).val) (R₀).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  obtain ⟨e⟩ := hJ
  constructor
  · rintro ⟨b, hb, he, hp, hj⟩
    obtain ⟨e'⟩ := CuspClass.classify i J l (P₀) E b hb hp hj
    rw [← he]
    exact CuspClass.orbit i J l (P₀) M (E.axis ∘ j) b (CuspAdapted.simple E j) hb e e'
  rintro ⟨d, hd⟩
  have hf := (M.geometric_mem d.val).mp d.property
  obtain ⟨T, hT⟩ := exists_actual_geometric_marking_pants_image l E d.val hf
  obtain ⟨e'⟩ := marking l (E.axis ∘ j) (T.axis ∘ j) (CuspAdapted.simple E j)
    (CuspAdapted.simple T j) d.val hf (fun t => hT (j t))
  refine ⟨T.axis ∘ j, CuspAdapted.simple T j, ?_, of_isomorphism i J (e'.symm.trans e)⟩
  rw [Function.comp_apply, hT]
  exact hd

local notation "B₀" => (N₀).family.action (A₀) hA₀

def short (X : actualWPModuli g nn (A₀)) : Set (Cycle (P₀)) :=
  {c | CuspCells.candidate hs k (i, J) c ∧ CuspCells.length hs k L c X ∈ Ioc 0 (L i)}

set_option maxHeartbeats 2300000 in
-- Every candidate lies in the geometric orbit of any fixed candidate.
include hL Slices in
lemma finite (X : actualWPModuli g nn (A₀)) : (short hs i J L X).Finite := by
  let l := classicalLift (Deck (R₀).val) (R₀).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  let M := (M₀)
  let y := Protected.marking g nn (A₀) X
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep y
  have hy : BorderedWP.toMarkedClass ρ = y := hρ
  rcases (short hs i J L X).eq_empty_or_nonempty with h | ⟨c₀, hc₀⟩
  · exact h ▸ Set.finite_empty
  obtain ⟨b, hb, _, hp, hj⟩ := hc₀.1
  obtain ⟨e⟩ := CuspClass.classify i J l (P₀) (S₀).pants b hb hp hj
  have hf := (CuspMinimum.finite (B₀) ρ (b 0) (L i)).image Subtype.val
  apply (hf.preimage (Subtype.val_injective.injOn :
    InjOn (Subtype.val : Cycle (P₀) → _) _)).subset
  intro c hc
  obtain ⟨⟨a, ha, he, hpa, hja⟩, ht⟩ := hc
  obtain ⟨e'⟩ := CuspClass.classify i J l (P₀) (S₀).pants a ha hpa hja
  have hw : c.val ∈ ReferenceWordOrbit M (b 0).deck := by
    rw [← he]
    exact CuspClass.orbit i J l (P₀) M b a hb ha e e'
  refine ⟨⟨c.val, hw⟩, ?_, rfl⟩
  have hu : cycleLength y c ≤ L i := ht.2
  rw [← hy, cycleLength_interior ρ c (CuspBounds.interior (a 0) c he)] at hu
  exact hu

lemma value_le (X : actualWPModuli g nn (A₀)) (c : Cycle (P₀))
    (h : c ∈ short hs i J L X) :
    CuspCells.value hs k L (i, J) X ≤ ENNReal.ofReal (CuspCells.length hs k L c X) := by
  classical
  unfold CuspCells.value CuspCells.score
  refine iInf_le_of_le c ?_
  split
  · exact le_rfl
  · exact (by contradiction)

include hL Slices in
lemma attained (X : actualWPModuli g nn (A₀)) (h : CuspCells.value hs k L (i, J) X < ⊤) :
    ∃ c ∈ short hs i J L X, CuspCells.value hs k L (i, J) X =
      ENNReal.ofReal (CuspCells.length hs k L c X) := by
  classical
  have hn : (short hs i J L X).Nonempty := by
    obtain ⟨c, hc, ht⟩ := (CuspCells.score_finite (CuspCells.length hs k L) (L i)
      (CuspCells.candidate hs k (i, J)) X).mp h
    exact ⟨c, hc, ht⟩
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image (short hs i J L X)
    (fun c => CuspCells.length hs k L c X) (finite hs i J L hL Slices X) hn
  refine ⟨c, hc, le_antisymm (value_le hs i J L X c hc) ?_⟩
  unfold CuspCells.value CuspCells.score
  apply le_iInf
  intro d
  split
  · exact ENNReal.ofReal_le_ofReal (hmin d (by assumption))
  exact le_top

end WP.V5.GenuineChildCut.CuspType
end
