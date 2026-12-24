import Papers.WP.Proof.Tight.JointCuspLinked
import Papers.WP.Proof.Tight.JointCuspParent

/-! Read the actual two-sided markings. Off a null event the parent
minimum gives both tight regions in the measured cut integral. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspFit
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

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest CuspChoice
open CuspPartition PantsLeaf

local notation "K₀" c:max => (W₀).typeData _ _ (stable g i J hs c)
local notation "Q₀" c:max => (K₀ c).referencePeripheral
local notation "B₀" x:max c:max => CuspKernel.lengths g i J L x c
local notation "μ₀" => markedFNMeasure ((N₀).family.coordinates (A₀) hA₀)
local notation "hS₀" => ∀ g n (st : Stable g n) A hA, (Slices.typeSource g n st).toOriginal A hA =
  (actualWPStableModuliEquiv g n A st hA).symm

lemma waist (E : ReferencePants (R₀) (P₀) g) (j : Fin 1 ↪ Fin (pantsDimension g nn))
    (hJ : CuspBounds.Labelled i J E j) :
    word (P₀) p (E.axis (j 0)).deck = word (P₀) p ((P₀).generator (Fin.castAdd (k + 1) i)) := by
  let l := classicalLift (Deck (R₀).val) (R₀).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  obtain ⟨e⟩ := hJ
  have h := CuspType.of_isomorphism i J e
  exact ((CuspCriterion.new_iff l (P₀) E p (Fin.castAdd (k + 1) i) (Fin.natAdd p 0)
    (by simp) (by simp) (E.axis ∘ j) (CuspAdapted.simple E j)
    (protected_nonzero hs (P₀) E i)).mpr h.1).1

set_option maxHeartbeats 1800000 in
-- Take one representative of each unoriented simple word before excluding ties.
lemma separated (E : ReferencePants (R₀) (P₀) g)
    (C : MeasurablePhysicalFNCoordinates E (A₀)) (j : Fin 1 ↪ Fin (pantsDimension g nn)) :
    ∀ᵐ q ∂(μ₀), ∀ ρ : MarkedRepresentation (P₀) (A₀), toMarkedClass ρ = q →
      ∀ y : ActualSimpleOriginalCurve (R₀).val,
        Disjoint (pslAxisTrace (R₀).val (E.axis (j 0))) (pslAxisTrace (R₀).val y.val) →
        radius C (j 0) q ≠ len ρ y := by
  let l := classicalLift (Deck (R₀).val) (R₀).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  let U (c : Cycle (P₀)) := ∃ y : ActualSimpleOriginalCurve (R₀).val, cycle (P₀) y = c ∧
    Disjoint (pslAxisTrace (R₀).val (E.axis (j 0))) (pslAxisTrace (R₀).val y.val)
  have h : ∀ᵐ q ∂(μ₀), ∀ c : Cycle (P₀), U c → radius C (j 0) q ≠ cycleLength q c := by
    apply ae_all_iff.mpr
    intro c
    by_cases hu : U c
    · obtain ⟨y, rfl, hd⟩ := hu
      have hw := CuspMeasured.disjoint hg₀ Slices (A₀) hA₀ l (E.axis (j 0)) y.val
        (E.simple (j 0)) y.property hd
      filter_upwards [hw] with q hq
      obtain ⟨ρ, hρ⟩ := Quot.exists_rep q
      have hρ' : toMarkedClass ρ = q := hρ
      intro _
      rw [← hρ', length_eq]
      exact fun he => hq ρ hρ' ((C.actualLength ρ (j 0)).symm.trans he)
    exact Filter.Eventually.of_forall fun _ h => (hu h).elim
  filter_upwards [h] with q hq
  intro ρ hρ y hd
  have hh := hq _ ⟨y, rfl, hd⟩
  rw [← hρ, length_eq] at hh
  rwa [← hρ]

def Reassemble (E : ReferencePants (R₀) (P₀) g)
    (j : Fin 1 ↪ Fin (pantsDimension g nn))
    (ι : ∀ c : Fin 2, Deck (K₀ c).reference.val →* Deck (R₀).val) : Prop :=
  ∀ (x : PositiveLengths 1) (ρ : MarkedRepresentation (P₀) (A₀)),
    x.val 0 = physicalLength (ρ.val.hom (E.axis (j 0)).deck) →
    x.val 0 ≤ L i →
    ∀ τ : ∀ c : Fin 2, MarkedRepresentation (Q₀ c) (B₀ x c),
    (∀ c, (τ c).val = restrictMarkedHolonomy (ι c) ρ.val) →
    Tight (inner g i J) (τ 0) → Tight (outer g i J) (τ 1) →
    Minimum L (x.val 0) ρ

set_option maxHeartbeats 1800000 in
-- The two sides have different dependent boundary tuples and genera.
lemma pieces_iff (hS : hS₀)
    (x : PositiveLengths 1) (τ : ∀ c : Fin 2, MarkedRepresentation (Q₀ c) (B₀ x c)) :
    (fun c => (Slices.typeSource _ _ (stable g i J hs c)).originalChildQuotient (B₀ x c)
      (inherited_nonneg g i J L hL x c) (toMarkedClass (τ c))) ∈
        Set.pi univ (CuspMask.pieces g i J L x) ↔
      Tight (inner g i J) (τ 0) ∧ Tight (outer g i J) (τ 1) := by
  let y := fun c => (Slices.typeSource _ _ (stable g i J hs c)).originalChildQuotient
    (B₀ x c) (inherited_nonneg g i J L hL x c) (toMarkedClass (τ c))
  have h₀ : y 0 ∈ CuspMask.pieces g i J L x 0 ↔ Tight (inner g i J) (τ 0) := by
    have h := inherited_nonneg g i J L hL x 0
    change (Slices.typeSource _ _ (stable g i J hs 0)).toOriginal (B₀ x 0) h
      (toModuli (τ 0)) ∈ CuspMask.region (B₀ x 0) (inner g i J) 3 ↔ _
    rw [hS]
    refine (CuspMask.read (stable g i J hs 0) _ h (inner g i J) 3
      (toMarkedClass (τ 0))).trans ⟨necessary _ _, sufficient (g := 0) (by decide)
        (K₀ 0).pants _ _ ?_⟩
    intro d
    exact (congrFun (inner_lengths g i J L x.val) (Fin.natAdd 3 d)).trans
      (Fin.append_right _ _ _)
  have h₁ : y 1 ∈ CuspMask.pieces g i J L x 1 ↔ Tight (outer g i J) (τ 1) := by
    have h := inherited_nonneg g i J L hL x 1
    change (Slices.typeSource _ _ (stable g i J hs 1)).toOriginal (B₀ x 1) h
      (toModuli (τ 1)) ∈ CuspMask.region (B₀ x 1) (outer g i J) p ↔ _
    rw [hS]
    refine (CuspMask.read (stable g i J hs 1) _ h (outer g i J) p
      (toMarkedClass (τ 1))).trans ⟨necessary _ _, sufficient hs (K₀ 1).pants _ _ ?_⟩
    intro d
    exact (congrFun (outer_lengths g i J L x.val) (Fin.natAdd p d)).trans
      (Fin.append_right _ _ _)
  refine ⟨fun h => ⟨h₀.mp (h 0 trivial), h₁.mp (h 1 trivial)⟩, ?_⟩
  intro h c _
  fin_cases c
  · exact h₀.mpr h.1
  exact h₁.mpr h.2


include hL

set_option maxHeartbeats 4000000 in
-- Simultaneously read a marked representative and both child points on the same fibre.
set_option maxRecDepth 6500 in
-- The dependent slots are indexed by the original two-component cut.
theorem reduction (hS : hS₀) :
    ∃ (E : ReferencePants (R₀) (P₀) g)
      (j : Fin 1 ↪ Fin (pantsDimension g nn))
      (ι : ∀ c : Fin 2, Deck (K₀ c).reference.val →* Deck (R₀).val),
      CuspBounds.Labelled i J E j ∧
      (∀ c, CuspTag.Side (P₀) (E.axis ∘ j) (D) c (Q₀ c) (ι c)) ∧
      (Reassemble hs i J L E j ι → CuspGluing.CellIntegral hs L k i J) := by
  obtain ⟨E, C, j, F, ι, ht, hJ, hM, hF, hRep, hInt⟩ :=
    CuspLinked.reduction hs i J L hL Slices (hS _ _ _ _ _)
  refine ⟨E, j, ι, hJ, ht, fun hR => hInt ?_⟩
  refine ⟨CuspMask.pieces g i J L, CuspMask.fits g i J L hs hL, ?_⟩
  have hU := separated hs L hL Slices E C j
  have hM' := MeasurePreserving.symm F hM
  rw [← hM'.map_eq] at hU
  let _ (c : Fin (D).components) :
      SigmaFinite (positiveCoordinateMeasure ((D).genus c) ((D).boundaryCount c)) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
      rw [positiveCoordinateMeasure_map]
      infer_instance)
  have h' := Measure.ae_ae_of_ae_prod (ae_of_ae_map F.symm.measurable.aemeasurable hU)
  filter_upwards [h'] with x hx
  intro hl
  filter_upwards [hx] with z hz
  let q := F.symm (x, z)
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep q
  have hq : toMarkedClass ρ = q := hρ
  have hρ' : F (toMarkedClass ρ) = (x, z) := F.eq_symm_apply.mp hq
  have ht' : x.val 0 = radius C (j 0) q := by
    have h := hF (F.symm (x, z)) 0
    rw [F.apply_symm_apply] at h
    exact h
  have hr : x.val 0 = physicalLength (ρ.val.hom (E.axis (j 0)).deck) := by
    rw [← hq] at ht'
    exact ht'.trans (C.actualLength ρ (j 0))
  have hLift (c : Fin 2) :
      let T := Slices.typeSource _ _ (stable g i J hs c)
      let h := inherited_nonneg g i J L hL x c
      ∃ τ : MarkedRepresentation (Q₀ c) (B₀ x c),
        τ.val = restrictMarkedHolonomy (ι c) ρ.val ∧
        (T.family.coordinates (B₀ x c) h).chart.symm (z.2 c) = toMarkedClass τ := by
    intro T h
    have hh := hRep ρ c
    dsimp only at hh
    rw [hρ'] at hh
    obtain ⟨_, τ, hτ, hχ⟩ := hh
    refine ⟨τ, hτ, ?_⟩
    exact (T.family.coordinates _ h).chart.symm_apply_eq.mpr hχ.symm
  choose τ hτ hχ using hLift
  have hy : (fun c =>
      let T := Slices.typeSource _ _ (stable g i J hs c)
      let h := inherited_nonneg g i J L hL x c
      T.originalChildQuotient _ h ((T.family.coordinates _ h).chart.symm (z.2 c))) =
      fun c => (Slices.typeSource _ _ (stable g i J hs c)).originalChildQuotient (B₀ x c)
        (inherited_nonneg g i J L hL x c) (toMarkedClass (τ c)) := by
    funext c
    exact congrArg ((Slices.typeSource _ _ (stable g i J hs c)).originalChildQuotient _
      (inherited_nonneg g i J L hL x c)) (hχ c)
  have hX : (N₀).toOriginal (A₀) hA₀ (forgetMarking (P₀) (A₀) q) =
      (actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀).symm (toModuli ρ) := by
    rw [hS, ← hq]
    rfl
  refine (Iff.trans ((Iff.of_eq (congrArg (CuspShortest.Least hs L (x.val 0)) hX)).trans
    (CuspAxisTest.read L hs hL _ ρ)) ?_)
  refine Iff.trans ?_ ((pieces_iff hs i J L hL Slices hS x τ).symm.trans
    (Iff.of_eq (congrArg (fun y => y ∈ Set.pi univ (CuspMask.pieces g i J L x)) hy.symm)))
  refine ⟨fun hmin => ?_, fun h => hR x ρ hr hl τ hτ h.1 h.2⟩
  have hSel : CuspParent.Selected L i ρ (E.axis (j 0)) (x.val 0) :=
    ⟨hmin, hl, waist hs i J E j hJ, fun y hd he => hz ρ hq y hd (ht'.symm.trans he)⟩
  exact ⟨CuspParent.inner_tight L i J g x _ _ _ (ht 0) ρ hSel (τ 0) (hτ 0),
    CuspParent.outer_tight L i J g x _ _ _ (ht 1) ρ hSel (τ 1) (hτ 1)⟩

end WP.V5.GenuineChildCut.CuspFit
end
