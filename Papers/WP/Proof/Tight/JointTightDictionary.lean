import Papers.WP.Proof.Tight.JointTightMark
import Papers.WP.Proof.Tight.JointTightAnnulus
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkingAmbientBinding
import Papers.WP.Proof.Local.GenuineCutModuli.ActualLabelledOrbitMembership

/-! All interior simple classes occur in the original finite
primitive windows. The same cardinalities force completeness for any
length-preserving identification of the simple classes. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightDictionary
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

open WP.V5.Stage1.TrueCutRecording WP.V5.SourceCuspLabels
local notation "I₀" => jointGeometry.toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison (I₀) (h₀)
local notation "U₀" => actualWPAmbientRealizationOfCohomologicalComparison (I₀) (h₀)
local notation "hU" => actual_wp_ambient_complete_of_cohomological_comparison (I₀) (h₀)
local notation "G₀" => actual_wp_source_bundle_of_cohomological_comparison (I₀) (h₀)
local notation "Y₀" => actualWPModuli g n (A₀)

abbrev Named (p : X₀) (L : ℝ) :=
  {c : Cycle (P₀) // (¬ ∃ i, boundary (P₀) i = c) ∧ cycleLength p c ≤ L}

abbrev Short (Y : Y₀) (L : ℝ) :=
  {γ : (H₀).Primitive g n Y // (H₀).simple γ ∧ (H₀).length γ ≤ L}

set_option maxHeartbeats 3200000 in
-- One actual ambient deck marking identifies every original singleton window simultaneously.
set_option maxRecDepth 6400 in
-- The two marked classes have the same underlying holonomy.
theorem short_of_mark (ρ : MarkedRepresentation (P₀) (A₀))
    (L : ℝ) (Y : Y₀) (hY : (S₀).moduli (FN.toUnmarkedClass
      ⟨ρ.val, ((actualZeroSliceIdentification (P₀)).admissible_iff ρ.val).mp ρ.property⟩) = Y) :
    ∃ f : Named hg (toMarkedClass ρ) L → Short Y L, Injective f := by
  classical
  subst Y
  let τ : FN.MarkedRepresentation (P₀) := ⟨ρ.val,
    ((actualZeroSliceIdentification (P₀)).admissible_iff ρ.val).mp ρ.property⟩
  let Y := (S₀).moduli (FN.toUnmarkedClass τ)
  let B := (U₀).model g n Y
  let m := chosenSourceLift B.surface
  let _ : DiscreteTopology m.group := source_lift_discrete B.surface m
  let _ : IsCancelSMul m.group ℍ := source_lift_free B.surface m
  let l := classicalLift (Deck (R₀).val) (R₀).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  obtain ⟨T, f, F, hF, hRead, hAct, hAx, hPer⟩ :=
    exists_original_ambient_deck_marking (U₀) (hU) W₀ hg τ
  have hPhys (d : Deck (R₀).val) : physicalLength (f d : PSL2) = physicalLength (τ.val.hom d) :=
    by rw [hRead, physicalLength_conjugate]
  let W := originalAmbientWindowReferenceWords B (hU g n Y) ((G₀).regularity g n hg Y)
    m f (r := 1) (W := L)
  have hall (c : Named hg (toMarkedClass ρ) L) : ∃ ω : Window B 1 L, W ω 0 = code c.val := by
    obtain ⟨a, ha⟩ := CuspAxisTest.represent c.val c.property.1
    let u := CuspGuard.singleton a.val
    let x := fun i => referenceWordClass (u i).deck
    let o : MulAction.orbit (MappingClass (P₀) (M₀)) x := ⟨x, MulAction.mem_orbit_self _⟩
    have hL (i) : originalMarkedWordLength τ (o.val i) ≤ L := by
      have h := c.property.2
      rw [← ha, CuspAxisTest.length_eq] at h
      exact h
    obtain ⟨ω, hω, _⟩ := exists_original_ambient_window_of_reference_orbit (U₀) (hU) W₀ hg Y
      (actualCanonicalWPWindowCuspLabels (I₀) (h₀) g n hg)
      (actual_canonical_WP_window_source_labels (I₀) (h₀) g n hg)
      τ l u (CuspGuard.simple a) f F hF hPhys hAct hAx hPer o hL
    refine ⟨ω, ?_⟩
    rw [← ha]
    exact congrFun hω 0
  choose ω hω using hall
  let b : Named hg (toMarkedClass ρ) L → Short Y L := fun c =>
    ⟨(ω c).val 0, (ω c).property.2.1 0, (ω c).property.2.2.2 0⟩
  refine ⟨b, ?_⟩
  intro c d h
  have he : ω c = ω d := by
    apply Subtype.ext
    funext i
    fin_cases i
    exact congrArg Subtype.val h
  apply Subtype.ext
  apply TightMark.injective
  rw [← hω, ← hω, he]

set_option maxHeartbeats 1000000 in
-- Both quotient maps agree on the zero-length slice.
theorem short (Y : Y₀) (L : ℝ) :
    ∃ f : Named hg (marking g n (A₀) Y) L → Short Y L, Injective f := by
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep (marking g n (A₀) Y)
  have he : toMarkedClass ρ = marking g n (A₀) Y := hρ
  rw [← he]
  apply short_of_mark
  let e := actualWPStableModuliEquiv g n (A₀) hg (hA₀)
  let z := (actualZeroSliceIdentification (P₀)).moduli.toMeasurableEquiv
  have hy : toModuli ρ = e Y := by
    change (π₀) (toMarkedClass ρ) = e Y
    rw [he]
    exact (exists_marking g n hg (A₀) (hA₀)).choose_spec.2 Y
  rw [← (actualZeroSliceIdentification (P₀)).moduli_rep ρ, hy]
  exact (e.trans z).symm_apply_apply Y

theorem relation_eq {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val (0 + n)) :
    fillRelation (p := 0) (k := n) P = CuspDefect.relation P 0 := by
  have hs : range (fun i : Fin n => P.generator (Fin.natAdd 0 i)) = CuspDefect.freeSet P 0 := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, Nat.zero_le _, rfl⟩
    rintro ⟨i, _, rfl⟩
    refine ⟨⟨i.val, by omega⟩, congrArg P.generator (Fin.ext ?_)⟩
    simp
  unfold fillRelation CuspDefect.relation
  rw [hs]

theorem cap_iff {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val (0 + n))
    (a b : ReferenceUnorientedWord R) :
    cappedWord (p := 0) (k := n) P a = cappedWord (p := 0) (k := n) P b ↔
      CuspDefect.projection P 0 a = CuspDefect.projection P 0 b := by
  induction a using Quot.ind with
  | _ a =>
    induction b using Quot.ind with
    | _ b =>
      change Quot.mk (fillRelation (p := 0) (k := n) P) a =
        Quot.mk _ b ↔ Quot.mk (CuspDefect.relation P 0) a = Quot.mk _ b
      rw [relation_eq]

abbrev Cycles {g n : ℕ} {L : Fin n → ℝ} (X : actualWPModuli g n L) :=
  Cycle (actualWPPeripheral g n (wpSlice_admissible X).1)

def image {g n : ℕ} {L : Fin n → ℝ} (X : actualWPModuli g n L) (c : Cycles X) :=
  CuspDefect.projection (actualWPPeripheral g n (wpSlice_admissible X).1) 0 c.val

def zeroWord {g n : ℕ} {L : Fin n → ℝ} (X : actualWPModuli g n L) :=
  word (actualWPPeripheral g n (wpSlice_admissible X).1) 0 1

theorem changeIndex {m : ℕ} (L : Fin m → ℝ) (X : actualWPModuli g m L) (Y : Y₀)
    (h : (⟨m, L⟩ : Σ i : ℕ, Fin i → ℝ) = ⟨n, A₀⟩) (he : HEq Y X) :
    ∃ e : Cycles X ≃ Cycles Y, (∀ c, cycleLength (marking g n (A₀) Y) (e c) =
      cycleLength (marking g m L X) c) ∧
      (∀ a b, image Y (e a) = image Y (e b) ↔ image X a = image X b) ∧
      (∀ a, image Y (e a) = zeroWord Y ↔ image X a = zeroWord X) := by
  have hm : m = n := congrArg Sigma.fst h
  subst m
  have hL : L = (A₀) := eq_of_heq (Sigma.mk.inj h).2
  subst L
  have hY := eq_of_heq he
  subst X
  exact ⟨Equiv.refl _, fun _ => rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

local notation "Z₀" => TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0)
local notation "Y" X:max => tightCuspSurface jointGeometry X

theorem identify (X : Z₀) :
    ∃ e : Cycles X ≃ Cycles (Y X), (∀ c, cycleLength (marking g n (A₀) (Y X)) (e c) =
      jointTightRegions.cycles.length g (0+n) _ X c) ∧
      (∀ a b, image (Y X) (e a) = image (Y X) (e b) ↔
        jointTightRegions.cycles.cap g 0 n (fun _ => 0) (fun _ => 0) X a =
        jointTightRegions.cycles.cap g 0 n (fun _ => 0) (fun _ => 0) X b) ∧
      (∀ a, image (Y X) (e a) = zeroWord (Y X) ↔
        jointTightRegions.cycles.cap g 0 n (fun _ => 0) (fun _ => 0) X a =
        jointTightRegions.cycles.nullClass g 0 n (fun _ => 0) (fun _ => 0) X) := by
  have h : HEq (Y X) X := by
    rw [← tightCuspMeasurableEquiv_apply]
    exact indexMeasurableEquiv_apply_HEq
      (fun i : Σ k : ℕ, Fin k → ℝ => jointGeometry.Moduli g i.1 i.2) (tightCuspIndex_eq n) X
  obtain ⟨e, hl, hc, hz⟩ := changeIndex _ X (Y X) (tightCuspIndex_eq n) h
  let P := actualWPPeripheral g (0 + n) (wpSlice_admissible X).1
  exact ⟨e, hl, fun a b => (hc a b).trans (cap_iff P a.val b.val).symm,
    fun a => (hz a).trans (cap_iff P a.val (referenceUnorientedWord 1)).symm⟩

variable (Q : TightGeodesicGeometry jointGeometry jointTightRegions (H₀))

abbrev Simple (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0)) :=
  {γ : Q.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X // Q.simple γ}

variable (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))

def read (γ : Simple Q X) : Cycles (Y X) := (identify X).choose (Q.simpleCycle γ.val γ.property)

theorem read_injective : Injective (read Q X) := by
  intro a b he
  apply Subtype.ext
  exact Q.simpleCycle_injective _ _ a.property b.property ((identify X).choose.injective he)

theorem read_length (γ : Simple Q X) :
    cycleLength (marking g n (A₀) (Y X)) (read Q X γ) = Q.length γ.val :=
  ((identify X).choose_spec.1 _).trans (Q.simpleCycle_length γ.val γ.property)

theorem read_cap (a b : Simple Q X) :
    image (Y X) (read Q X a) = image (Y X) (read Q X b) ↔ Q.cap a.val = Q.cap b.val :=
  ((identify X).choose_spec.2.1 (Q.simpleCycle a.val a.property)
    (Q.simpleCycle b.val b.property)).trans (by
    rw [Q.simpleCycle_cap, Q.simpleCycle_cap])

theorem read_null (a : Simple Q X) :
    image (Y X) (read Q X a) = zeroWord (Y X) ↔
      Q.cap a.val = jointTightRegions.cycles.nullClass g 0 n (fun _ => 0) (fun _ => 0) X :=
  ((identify X).choose_spec.2.2 (Q.simpleCycle a.val a.property)).trans (by
    rw [Q.simpleCycle_cap])

set_option maxHeartbeats 1500000 in
-- The short primitive window is finite, so a length-bounded injection in both directions suffices.
theorem complete (c : Cycles (Y X)) (hc : ¬ ∃ i, boundary
    (actualWPPeripheral g n (wpSlice_admissible (Y X)).1) i = c) :
    ∃ γ : Simple Q X, read Q X γ = c := by
  classical
  let p := marking g n (A₀) (Y X)
  let L := cycleLength p c
  let e := Q.cuspPrimitiveEquiv g n X
  let h := (wpSlice_admissible (Y X)).1
  obtain ⟨f, hf⟩ := short h (Y X) L
  let b : Short (Y X) L → Simple Q X := fun d => ⟨(e.symm d.val).val,
    (Q.cuspPrimitive_simple g n X _).mp (by
      change (H₀).simple (e (e.symm d.val))
      rw [Equiv.apply_symm_apply]
      exact d.property.1)⟩
  have hb : Injective b := by
    intro a d he
    have he' := congrArg Subtype.val he
    exact Subtype.ext (e.symm.injective (Subtype.ext he'))
  have hl (d : Short (Y X) L) : Q.length (b d).val ≤ L := by
    change Q.length (e.symm d.val).val ≤ L
    rw [← Q.cuspPrimitive_length g n X (e.symm d.val), Equiv.apply_symm_apply]
    exact d.property.2
  let u : Short (Y X) L → ↥((H₀).shortPrimitive (Y X) L) := fun d =>
    ⟨d.val, ((H₀).mem_shortPrimitive (Y X) L _).mpr d.property.2⟩
  let _ : Finite (Short (Y X) L) := Finite.of_injective u
    (fun _ _ he => by
      have he' := congrArg Subtype.val he
      exact Subtype.ext he')
  let _ : Finite (Named h p L) := Finite.of_injective f hf
  let a : Short (Y X) L → Named h p L := fun d => ⟨read Q X (b d), by
    rintro ⟨i, hi⟩
    have hl' := read_length Q X (b d)
    rw [← hi] at hl'
    exact (Q.length_pos _).ne ((boundary_length p i).symm.trans hl'),
    (read_length Q X (b d)).trans_le (hl d)⟩
  have ha : Injective a :=
    fun _ _ he => hb (read_injective Q X (congrArg Subtype.val he))
  obtain ⟨d, hd⟩ := Finite.surjective_of_injective (ha.comp hf) ⟨c, hc, le_rfl⟩
  have he := congrArg Subtype.val hd
  exact ⟨b (f d), he⟩

end WP.V5.GenuineChildCut.TightDictionary
end
