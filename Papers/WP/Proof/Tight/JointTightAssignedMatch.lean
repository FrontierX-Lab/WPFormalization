import Papers.WP.Proof.Tight.JointTightAssignedReflect
import Papers.WP.Proof.Tight.JointTightStatic
import Papers.WP.Proof.Tight.JointTightIntegration
import Papers.WP.Proof.Local.TightPowerSpectrum

/-! Recover the parent tightness conditions from all child tests by
minimizing over all nonzero lengths in each retained class. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.GenuineChildCut.TightAssignedMatch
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
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open TightAssigned TightAssignedMass TightAssignedParent TightAssignedReflect TightWords
open CuspCarry

variable {p n k g : ℕ} {R : CofiniteSurfaceGroup}
    {P : PeripheralSystem R.val (p + n)} {A : Fin (p + n) → ℝ}

/-- Least positive length in an unoriented capped class. -/
def Least (q : MarkedClass P A) (d : Deck R.val) (v : ReferenceUnorientedWord R) : Prop :=
  CuspDefect.projection P p v = word P p d ∧ 0 < TightWords.length q v ∧
  ∀ w, CuspDefect.projection P p w = word P p d → 0 < TightWords.length q w →
    TightWords.length q v ≤ TightWords.length q w

def SimpleMinima (q : MarkedClass P A) (u : Fin k → PSLAxis R.val) : Prop :=
  ∀ (z : Fin p ⊕ Fin k) (v : ReferenceUnorientedWord R),
    0 < TightWords.length q (referenceUnorientedWord (name P u z)) →
    Least q (name P u z) v → Simple P v

def NoCrossing (q : MarkedClass P A) (u : Fin k → PSLAxis R.val) : Prop :=
  ∀ (z : Fin p ⊕ Fin k) (y : ActualSimpleOriginalCurve R.val),
    0 < TightWords.length q (referenceUnorientedWord (name P u z)) →
    Least q (name P u z) (referenceUnorientedWord y.val.deck) →
    ∀ i : Fin k, ¬pslConjugateOrInverse y.val.deck (u i).deck →
      ¬Disjoint (pslAxisTrace R.val (u i)) (pslAxisTrace R.val y.val) → False

theorem unique_of_least (q : MarkedClass P A) (d : Deck R.val)
    (h : ∀ v, Least q d v → v = referenceUnorientedWord d)
    (v : ReferenceUnorientedWord R) (he : CuspDefect.projection P p v = word P p d)
    (hp : 0 < TightWords.length q v)
    (hl : TightWords.length q v ≤ TightWords.length q (referenceUnorientedWord d)) :
    v = referenceUnorientedWord d := by
  let f := TightWords.length q
  let B := {x | ∃ w, CuspDefect.projection P p w = word P p d ∧ 0 < f w ∧ f w = x ∧ x ≤ f v}
  have hB : B.Finite := by
    apply (TightMinimum.positive_spectrum q (f v)).subset
    rintro x ⟨w, _, hw, hx, ht⟩
    exact ⟨w, hw, hx, ht⟩
  obtain ⟨x, ⟨w, hw, hw', rfl, hwv⟩, hm⟩ :=
    Set.exists_min_image B id hB ⟨f v, v, he, hp, rfl, le_rfl⟩
  have hmin : Least q d w := by
    refine ⟨hw, hw', fun a ha ha' => ?_⟩
    by_cases hle : f a ≤ f v
    · exact hm (f a) ⟨a, ha, ha', rfl, hle⟩
    exact hwv.trans (le_of_not_ge hle)
  have heq := h w hmin
  exact h v ⟨he, hp, fun a ha ha' => hl.trans (heq ▸ hmin.2.2 a ha ha')⟩

section Chamber

variable (D : MulticurveCutData p k) (a : Fin n → Fin D.components)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (u : Fin k → PSLAxis R.val)
    {S : Fin D.components → CofiniteSurfaceGroup}
    (Q : ∀ c, PeripheralSystem (S c).val ((TightAssigned.extend D a).boundaryCount c))
    (T : ∀ c, ReferencePants (S c) (Q c) (D.genus c))
    (j : ∀ c, Deck (S c).val →* Deck R.val)
    (hSide : ∀ c, CuspTag.Side P u (TightAssigned.extend D a) c (Q c) (j c))
    (hReady : Ready u (TightAssigned.extend D a) S Q j)
    (hcut : IsSimpleCut R.val u)
    (hst : Stable g p) (E : ReferencePants R P g)

include hs T hSide hReady hcut in
theorem static : TightMarked.Static P (fun i => referenceUnorientedWord (u i).deck) := by
  refine ⟨?_, fun i => ?_, fun i t h => TightStatic.apart _ _ (hcut.2 i t h)⟩
  · intro i t hit
    apply TightAssignedApart.seams D a hs u Q T j hSide hReady.2
    exact congrArg (CuspDefect.projection P p) hit
  have hv : Simple P (referenceUnorientedWord (u i).deck) :=
    ⟨cycle P ⟨u i, hcut.1 i⟩, rfl⟩
  refine ⟨simple_primitive hv, hv, ?_, ?_⟩
  · exact fun h => TightAssignedLive.alive D a hs u Q T j hSide hReady.2 i
      ((CuspDefect.projection_eq_capped P _ _).mpr h)
  exact fun b h => TightAssignedLive.distinct D a hs u Q T j hSide hReady.2 i b
    ((CuspDefect.projection_eq_capped P _ _).mpr h)

include hs T hSide hReady hst E in
theorem nonzero (z : Fin p ⊕ Fin k) : word P p (name P u z) ≠ word P p 1 := by
  cases z with
  | inl i => exact TightAssignedInk.survives P E hst i
  | inr i => exact TightAssignedLive.alive D a hs u Q T j hSide hReady.2 i

variable {L : Fin p → ℝ} {K : Fin n → ℝ}
    (x : PositiveLengths k) (ρ : MarkedRepresentation P (Fin.append L K))
    (hρ : ∀ i, physicalLength (ρ.val.hom (u i).deck) = x.val i)
    (τ : ∀ c, MarkedRepresentation (Q c) (inherited D a L K x c))
    (hτ : ∀ c, (τ c).val = restrictMarkedHolonomy (j c) ρ.val)
    (ht : ∀ c, TightCutKernel.test (order D a c) (D.boundaryCount c) (toMarkedClass (τ c)))
    (hSimple : SimpleMinima (toMarkedClass ρ) u)
    (hCross : NoCrossing (toMarkedClass ρ) u)

include hρ in
theorem value (z : Fin p ⊕ Fin k) :
    TightWords.length (toMarkedClass ρ) (referenceUnorientedWord (name P u z)) =
      Sum.elim L x.val z := by
  rw [TightWords.physical]
  cases z with
  | inl i =>
    exact (original_mixed_peripheral_physicalLength ρ (i.castAdd n)).trans
      (Fin.append_left L K i)
  | inr i => exact hρ i

include hs T hSide hReady hst E hρ hτ ht hSimple hCross in
theorem least (z : Fin p ⊕ Fin k)
    (hpos : 0 < TightWords.length (toMarkedClass ρ) (referenceUnorientedWord (name P u z)))
    (v : ReferenceUnorientedWord R) (hv : Least (toMarkedClass ρ) (name P u z) v) :
    v = referenceUnorientedWord (name P u z) := by
  have inj := TightAssignedReflect.unique D a hs u Q T j hSide hReady.2
  have eq : CuspDefect.projection P p v = word P p (name P u z) := hv.1
  obtain ⟨c, hc⟩ := hSimple z v hpos hv
  rcases c.property with ⟨i, hi⟩|⟨b, hb, hb'⟩
  · have hi' : v = referenceUnorientedWord (P.generator i) := (hi.trans hc).symm
    rw [hi'] at eq ⊢
    induction i using Fin.addCases with
    | left i =>
      have h : Sum.inl i = z := inj eq
      rw [← h]
      rfl
    | right i =>
      apply False.elim
      apply nonzero D a hs u Q T j hSide hReady hst E z
      exact eq.symm.trans ((word_one P p _).mpr
        (Subgroup.subset_normalClosure ⟨i.natAdd p, Nat.le_add_right _ _, rfl⟩))
  let y : ActualSimpleOriginalCurve R.val := ⟨b,hb'⟩
  have hy : v = referenceUnorientedWord y.val.deck := (hb.trans hc).symm
  rw [hy] at hv eq ⊢
  by_cases hi : ∃ i, pslConjugateOrInverse y.val.deck (u i).deck
  · obtain ⟨i,hi⟩ := hi
    have hu : word P p y.val.deck = word P p (u i).deck := Quot.sound (Or.inl hi)
    have hz : Sum.inr i = z := inj (hu.symm.trans eq)
    rw [← hz]
    exact Quot.sound hi
  have hd (i) : Disjoint (pslAxisTrace R.val (u i)) (pslAxisTrace R.val y.val) := by
    by_contra h
    exact hCross z y hpos hv i (not_exists.mp hi i) h
  have h₁ := TightAssignedReflect.strict D a hs u Q T j hSide hReady x ρ τ hτ ht y z hd eq
  have h₂ := hv.2.2 (referenceUnorientedWord (name P u z)) rfl hpos
  rw [TightWords.physical, value u x ρ hρ] at h₂
  exact (h₁.not_ge h₂).elim

include hs T hSide hReady hst E hρ hτ ht hSimple hCross in
theorem winner (z : Fin p ⊕ Fin k) (v : ReferenceUnorientedWord R)
    (hv : CuspDefect.projection P p v = word P p (name P u z))
    (hp : 0 < TightWords.length (toMarkedClass ρ) v)
    (hl : TightWords.length (toMarkedClass ρ) v ≤
      TightWords.length (toMarkedClass ρ) (referenceUnorientedWord (name P u z))) :
    v = referenceUnorientedWord (name P u z) :=
  unique_of_least _ _ (least D a hs u Q T j hSide hReady hst E x ρ hρ τ hτ ht hSimple hCross
    z (hp.trans_le hl)) v hv hp hl

include hs T hSide hReady hcut hst E hρ hτ ht hSimple hCross in
theorem parent : accepts u (toMarkedClass ρ) := by
  have hw := winner D a hs u Q T j hSide hReady hst E x ρ hρ τ hτ ht hSimple hCross
  refine ⟨?_, static D a hs u Q T j hSide hReady hcut, fun i => ?_⟩
  · apply (TightAssignedForward.criterion hst E (Equiv.refl _) ρ).mpr
    intro i y hy
    by_contra! hh
    have hl : TightWords.length (toMarkedClass ρ) (referenceUnorientedWord y.val.deck) ≤
        TightWords.length (toMarkedClass ρ) (referenceUnorientedWord (name P u (.inl i))) := by
      rw [TightWords.physical, TightWords.physical, name, Sum.elim_inl,
        original_mixed_peripheral_physicalLength]
      exact hh
    have hv := hw (.inl i) (referenceUnorientedWord y.val.deck) hy
      (by rw [TightWords.physical]; exact positive ρ y) hl
    exact internal P y ⟨i.castAdd n, Subtype.ext hv.symm⟩
  refine ⟨?_, fun v h => hw (.inr i) v ((CuspDefect.projection_eq_capped P _ _).mpr h)⟩
  rw [TightWords.physical]
  exact positive ρ ⟨u i, hcut.1 i⟩

end Chamber

section Actual

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable (hg : Stable g (p + n))
    (D : MulticurveCutData p k) (a : Fin n → Fin D.components)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (L : Fin p → ℝ) (K : Fin n → ℝ)

local notation "D₀" => TightAssigned.extend D a
local notation "S₀" => (W₀).typeData g (p + n) hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "A₀" => Fin.append L K
local notation "st₀" => fun c => TightAssigned.stable D a c hs
local notation "K₀" c:max => (W₀).typeData _ _ (TightAssigned.stable D a c hs)
local notation "Q₀" c:max => (K₀ c).referencePeripheral

def Geometry (l : SL2Lift (Deck (R₀).val)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] : Prop :=
  ∀ (E : ReferencePants (R₀) (P₀) g) (j : Fin k ↪ Fin (pantsDimension g (p + n)))
    (ι : ∀ c : Fin D.components, Deck (K₀ c).reference.val →* Deck (R₀).val),
    (let T := actualReferencePantsCut (R₀) l (P₀) E
     CuspChamber.Identified W₀ (R₀) l (P₀) T.classes T.injective T.simple T.disjoint
       (actual_reference_native_finite_area (R₀) l) j (D₀) (st₀) ι) →
    (∀ c, CuspTag.Side (P₀) (E.axis ∘ j) (D₀) c (Q₀ c) (ι c)) →
    Ready (E.axis ∘ j) (D₀) (fun c => (K₀ c).reference) (fun c => Q₀ c) ι →
    ∀ (x : PositiveLengths k) (ρ : MarkedRepresentation (P₀) (A₀)),
      (∀ i, physicalLength (ρ.val.hom (E.axis (j i)).deck) = x.val i) →
      ∀ τ : ∀ c : Fin D.components, MarkedRepresentation (Q₀ c) (inherited D a L K x c),
        (∀ c, (τ c).val = restrictMarkedHolonomy (ι c) ρ.val) →
        (∀ c, TightCutKernel.test (order D a c) (D.boundaryCount c) (toMarkedClass (τ c))) →
        SimpleMinima (toMarkedClass ρ) (E.axis ∘ j) ∧ NoCrossing (toMarkedClass ρ) (E.axis ∘ j)

set_option maxHeartbeats 2400000 in
-- Recover the child labels and the native lift on the same chamber representatives.
theorem chambers (hst : Stable g p) (l : SL2Lift (Deck (R₀).val)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] (h : Geometry hg D a hs L K l) :
    TightAssignedPhysical.Matches hg D a hs L K l := by
  intro E j ι hCh hSide x ρ hρ τ hτ
  let T (c : Fin D.components) : ReferencePants (K₀ c).reference (Q₀ c) (D.genus c) :=
    actualWPPants _ _ ((st₀) c)
  constructor
  · intro hw c
    exact TightAssignedForward.test D a (E.axis ∘ j) c (Q₀ c) (ι c) (hSide c)
      x ρ hw hρ (τ c) (hτ c) (hs c) (T c)
  intro ht
  let G := actualReferencePantsCut (R₀) l (P₀) E
  have hReady : Ready (E.axis ∘ j) (D₀) (fun c => (K₀ c).reference) (fun c => Q₀ c) ι := by
    have hh := CuspRecover.recover W₀ (R₀) l (P₀) G.classes G.injective G.simple G.disjoint
      (actual_reference_native_finite_area (R₀) l) j (D₀) (st₀) ι hCh
    exact CuspCarry.transport _ _ _ _ _ _ (fun i =>
      original_adapted_physical_word_eq_native (R₀) (P₀) l E (j i)) hh
  obtain ⟨h₁,h₂⟩ := h E j ι hCh hSide hReady x ρ hρ τ hτ ht
  exact parent D a hs (E.axis ∘ j) (fun c => Q₀ c) T ι hSide hReady
    (CuspAdapted.simple E j) hst E x ρ hρ τ hτ ht h₁ h₂

local notation "l₀" => classicalLift (Deck (R₀).val) (R₀).val.property.2

def Geometric : Prop :=
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  Geometry hg D a hs L K (l₀)

theorem fits (hst : Stable g p) (h : Geometric hg D a hs L K) :
    TightIntegration.Fits hg D hs a L K := by
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  exact chambers hg D a hs L K hst (l₀) h

end Actual

open TightTopology

def GeometricMatching : Prop :=
  ∀ {g p n k : ℕ} (o : topology.Orbit g p k), Stable g p → 0 < k →
    ∀ (hg : Stable g (p + n)) (L : Fin p → ℝ) (K : Fin n → ℝ),
      (∀ i, 0 ≤ L i) → (∀ i, 0 ≤ K i) →
      ∀ a : Fin n → Fin (topology.cut o).components,
        Geometric hg (topology.cut o) a (topology.cut_stable o) L K

theorem matching (h : GeometricMatching) : TightIntegration.Matching := by
  intro g p n k o hs hk hg L K hL hK a
  exact fits hg (topology.cut o) a (topology.cut_stable o) L K hs (h o hs hk hg L K hL hK a)

end WP.V5.GenuineChildCut.TightAssignedMatch
end
