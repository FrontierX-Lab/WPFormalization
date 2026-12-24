import Papers.WP.Proof.Tight.JointCuspGeneric
import Papers.WP.Proof.Tight.JointCuspValue

/-! Remove the auxiliary ordering of cell labels from the WP comparison. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspShortest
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

local notation "B₀" => (N₀).family.action (A₀) hA₀
local notation "M₀" => (S₀).markingGroup

def Strict (t : ℝ) (X : actualWPModuli g nn (A₀)) : Prop :=
  X ∈ admissible g nn (A₀) (p + 1) ∧ t ≤ L i ∧
    ∀ v : Fin p × Finset (Fin k), ∀ c ∈ CuspType.short hs v.1 v.2 L X,
      t ≤ CuspCells.length hs k L c X ∧
      (t = CuspCells.length hs k L c X → v = (i, J))

def Least (t : ℝ) (X : actualWPModuli g nn (A₀)) : Prop :=
  X ∈ admissible g nn (A₀) (p + 1) ∧
    ∀ v : Fin p × Finset (Fin k), ∀ c ∈ CuspType.short hs v.1 v.2 L X,
      t ≤ CuspCells.length hs k L c X

lemma implies (t : ℝ) (X : actualWPModuli g nn (A₀))
    (h : Strict hs i J L t X) : CuspValue.First hs i J L t X := by
  refine ⟨h.1, h.2.1, fun v c hc => ⟨(h.2.2 v c hc).1, fun hv => ?_⟩⟩
  refine (h.2.2 v c hc).1.lt_of_ne fun he => ?_
  have heq := (h.2.2 v c hc).2 he
  exact hv.ne (congrArg CuspCells.rank heq)

lemma necessary (t : ℝ) (X : actualWPModuli g nn (A₀))
    (h : CuspValue.First hs i J L t X) : Least hs L t X :=
  ⟨h.1, fun v c hc => (h.2.2 v c hc).1⟩

local notation "μ₀" => BorderedWP.markedFNMeasure ((N₀).family.coordinates (A₀) hA₀)
local notation "π₀" => BorderedWP.forgetMarking (P₀) (A₀)
local notation "f₀" => (N₀).toOriginal (A₀) hA₀

set_option maxHeartbeats 2500000 in
-- Read every simple competitor on the original WP point, even when the
-- measurable section has a different marking.
theorem unique (he : (f₀) = (actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀).symm)
    (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin 1 ↪ Fin (pantsDimension g nn)) (hJ : CuspBounds.Labelled i J E j) :
    ∀ᵐ x ∂(μ₀), ∀ v : Fin p × Finset (Fin k), ∀ c : Cycle (P₀),
      CuspCells.candidate hs k v c →
      radius C (j 0) x = CuspCells.length hs k L c ((f₀) ((π₀) x)) →
      v = (i, J) := by
  let l := classicalLift (Deck (R₀).val) (R₀).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  obtain ⟨E', C', j', q, hC', ⟨e⟩, hq⟩ :=
    CuspAdapted.exists_chart hg₀ Slices (A₀) hA₀ l (E.axis ∘ j) (CuspAdapted.simple E j)
  obtain ⟨e'⟩ := hJ
  have hJ' : CuspBounds.Labelled i J E' j' := ⟨e.trans e'⟩
  have hA' : Nonempty ((CuspAdapted.diagram l (P₀) (E'.axis ∘ j')
      (CuspAdapted.simple E' j')).Isomorphism (D)) := hJ'
  rw [CuspAdapted.diagram_eq] at hA'
  have hS := CuspSeparation.presentation E' l j' (show (D).components = 2 from rfl) hA'
  have h := CuspGeneric.measured hg₀ Slices (A₀) hA₀ l E' C' (j' 0) hC' hS
  have hq' := ((N₀).family.charts (A₀) hA₀).marked_invariant q
  rw [← hq'.map_eq] at h
  filter_upwards [ae_of_ae_map hq'.measurable.aemeasurable h] with x hx
  let x' := BorderedWP.move (P₀) (A₀) (B₀) q x
  let X := (f₀) ((π₀) x)
  let y := marking g nn (A₀) X
  have hy : (π₀) y = actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀ X :=
    (exists_marking g nn hg₀ (A₀) hA₀).choose_spec.2 X
  have hy' : (π₀) y = (π₀) x' := by
    rw [hy]
    dsimp only [X]
    rw [he]
    refine ((actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀).apply_symm_apply _).trans ?_
    exact ((B₀).orbit_fibres x x').mpr ⟨q, rfl⟩
  have ht : radius C' (j' 0) x' = radius C (j 0) x := by
    obtain ⟨ρ, hρ⟩ := Quot.exists_rep x
    have heq : BorderedWP.toMarkedClass ρ = x := hρ
    unfold x'
    rw [← heq, CuspMeasured.translate C' (B₀) (j' 0) q _ (hq 0) ρ]
    exact (C.actualLength ρ (j 0)).symm
  intro v c hc ht'
  have hi : ¬ ∃ r, boundary (P₀) r = c := by
    obtain ⟨a, _, ha, _⟩ := hc
    exact CuspBounds.interior (a 0) c ha
  have hw := CuspGeneric.orbit C' (B₀) (j' 0) l x' y hx hy' c hi (ht.trans ht')
  exact CuspGeneric.unique hs c hc ((CuspType.iff_orbit hs i J E' j' hJ' c).mpr hw)
def Exact (F : X₀ ≃ᵐ (Y₀)) : Prop :=
  let f := (N₀).toOriginal (A₀) hA₀
  let μ : Measure ((Fin 1 → ℝ) × CutFNPositiveChildren (D)) :=
    MeasureTheory.volume.prod (Measure.pi fun c => positiveCoordinateMeasure
      ((D).genus c) ((D).boundaryCount c))
  ∃ U : ∀ x c, Set (CuspKernel.Child g i J L x c),
    (∀ x, CuspKernel.Pieces g i J L x (U x)) ∧
    ∀ᵐ x ∂positiveLengthMeasure, x.val 0 ≤ L i → ∀ᵐ z ∂μ,
      let q := F.symm (x, z)
      let X := f (BorderedWP.forgetMarking (P₀) (A₀) q)
      let y := fun c =>
        let T := Slices.typeSource _ _ (stable g i J hs c)
        let h := inherited_nonneg g i J L hL x c
        T.originalChildQuotient _ h ((T.family.coordinates _ h).chart.symm (z.2 c))
      Least hs L (x.val 0) X ↔ y ∈ Set.pi univ (U x)

set_option maxHeartbeats 2500000 in
-- The comparison is now between a simple shortest length and the tight children.
lemma fits (he : (f₀) = (actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀).symm)
    (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin 1 ↪ Fin (pantsDimension g nn)) (hJ : CuspBounds.Labelled i J E j)
    (F : X₀ ≃ᵐ (Y₀)) (hF : ∀ q r, (F q).1.val r = (C.chart q).val.1 (j r))
    (hMeasure : MeasurePreserving F (μ₀)
      (positiveLengthMeasure.prod (MeasureTheory.volume.prod
        (Measure.pi fun c => positiveCoordinateMeasure ((D).genus c) ((D).boundaryCount c)))))
    (h : Exact hs i J L hL Slices F) : CuspValue.Fits hs i J L hL Slices F := by
  obtain ⟨U, hU, hu⟩ := h
  refine ⟨U, hU, ?_⟩
  have h₁ := unique hs i J L hL Slices he E C j hJ
  have hM := MeasurePreserving.symm F hMeasure
  rw [← hM.map_eq] at h₁
  let _ (c : Fin (D).components) :
      SigmaFinite (positiveCoordinateMeasure ((D).genus c) ((D).boundaryCount c)) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
      rw [positiveCoordinateMeasure_map]
      infer_instance)
  have h' := Measure.ae_ae_of_ae_prod (ae_of_ae_map F.symm.measurable.aemeasurable h₁)
  filter_upwards [hu, h'] with x hx hx'
  intro ht
  filter_upwards [hx ht, hx'] with z hz hz'
  have hr : x.val 0 = radius C (j 0) (F.symm (x, z)) := by
    have h := hF (F.symm (x, z)) 0
    rw [F.apply_symm_apply] at h
    exact h
  exact Iff.trans ⟨necessary hs i J L _ _, fun h =>
    implies hs i J L _ _ ⟨h.1, ht, fun v c hc =>
      ⟨h.2 v c hc, fun h₀ => hz' v c hc.1 (hr.symm.trans h₀)⟩⟩⟩ hz

set_option maxHeartbeats 3000000 in
-- Keep the inherited labels of the canonical positive source throughout the chart.
set_option maxRecDepth 6400 in
-- Both child chambers depend on the chosen length face.
theorem reduction (he : (N₀).toOriginal (A₀) hA₀ =
      (actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀).symm) :
    let K := fun c => (W₀).typeData _ _ (stable g i J hs c)
    ∃ (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
      (j : Fin 1 ↪ Fin (pantsDimension g nn)) (F : X₀ ≃ᵐ (Y₀))
      (ι : ∀ c : Fin 2, Deck (K c).reference.val →* Deck (R₀).val),
      CuspBounds.Labelled i J E j ∧
      MeasurePreserving F (BorderedWP.markedFNMeasure ((N₀).family.coordinates (A₀) hA₀))
        (positiveLengthMeasure.prod (MeasureTheory.volume.prod
          (Measure.pi fun c => positiveCoordinateMeasure ((D).genus c) ((D).boundaryCount c)))) ∧
      (∀ q r, (F q).1.val r = (C.chart q).val.1 (j r)) ∧
      (∀ (ρ : BorderedWP.MarkedRepresentation (P₀) (A₀)) (c : Fin 2),
        let y := F (BorderedWP.toMarkedClass ρ)
        let A := CuspKernel.lengths g i J L y.1 c
        ∃ (hA : ∀ r, 0 ≤ A r) (σ : BorderedWP.MarkedRepresentation (K c).referencePeripheral A),
          σ.val = restrictMarkedHolonomy (ι c) ρ.val ∧
          ((Slices.typeSource _ _ (stable g i J hs c)).family.coordinates A hA).chart
            (BorderedWP.toMarkedClass σ) = y.2.2 c) ∧
      (Exact hs i J L hL Slices F → CuspGluing.CellIntegral hs L k i J) := by
  obtain ⟨E, C, j, F, ι, hJ, hMeasure, hLength, hRep, hInt⟩ :=
    CuspValue.reduction hs i J L hL Slices he
  exact ⟨E, C, j, F, ι, hJ, hMeasure, hLength, hRep, fun h =>
    hInt (fits hs i J L hL Slices he E C j hJ F hLength hMeasure h)⟩

open CuspPartition PantsLeaf

def Floor (t : ℝ) (X : actualWPModuli g nn (A₀)) : Prop :=
  X ∈ admissible g nn (A₀) (p + 1) ∧
    ∀ a : Fin p, ∀ c : Cycle (P₀), (¬ ∃ r, boundary (P₀) r = c) →
      CuspDefect.projection (P₀) p c.val =
        CuspDefect.projection (P₀) p (boundary (P₀) (Fin.castAdd (k + 1) a)).val →
      CuspCells.length hs k L c X ≤ L a → t ≤ CuspCells.length hs k L c X

set_option maxHeartbeats 2300000 in
-- Return to the original protected free-homotopy condition after filling the cusps.
theorem floor_iff (t : ℝ) (X : actualWPModuli g nn (A₀)) :
    Floor hs L t X ↔ Least hs L t X := by
  let l := classicalLift (Deck (R₀).val) (R₀).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  let T := (S₀).pants
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rintro ⟨a, J⟩ c ⟨⟨b, hb, he, hp, _⟩, ht⟩
    refine h a c (CuspBounds.interior (b 0) c he) ?_ ht.2
    have hn := (CuspCriterion.new_iff l (P₀) T p (Fin.castAdd (k + 1) a)
      (Fin.natAdd p 0) (by simp) (by simp) b hb (protected_nonzero hs (P₀) T a)).mpr hp
    rw [← he]
    exact hn.1
  rintro ⟨hx, h⟩
  refine ⟨hx, ?_⟩
  intro a c hn hc ht
  have hpos : 0 < CuspCells.length hs k L c X :=
    cycleLength_interior_pos (marking g nn (A₀) X) c hn
  let i' := Fin.castAdd (k + 1) a
  have hnew : CuspDefect.projection (P₀) (p + 1) c.val ≠
      CuspDefect.projection (P₀) (p + 1) (boundary (P₀) i').val := by
    intro he
    refine hn ⟨i', (hx i' ?_ c he ?_).symm⟩
    · unfold i'
      rw [Fin.append_left]
      exact hpos.trans_le ht
    · unfold i'
      rw [Fin.append_left]
      exact ht
  rcases c.property with ⟨r, hr⟩ | ⟨A, ha, hsimple⟩
  · exact (hn ⟨r, Subtype.ext hr⟩).elim
  let b : Fin 1 → PSLAxis (R₀).val := fun _ => A
  have hb : IsSimpleCut (R₀).val b :=
    ⟨fun _ => hsimple, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  rw [← ha] at hc hnew
  have hp := CuspPartition.partition l (P₀) T p i' (Fin.natAdd p 0) (by simp)
    b hb hc (protected_nonzero hs (P₀) T a) hnew
  let G := CuspPartition.diagram l (P₀) b hb
  let J := Finset.univ.filter fun j : Fin k =>
    G.cuspVertex (Fin.natAdd p j.succ) = G.cuspVertex i'
  refine h (a, J) c ⟨⟨b, hb, ha, hp, fun j => ?_⟩, hpos, ht⟩
  change j ∈ J ↔ G.cuspVertex (Fin.natAdd p j.succ) = G.cuspVertex i'
  simp [J]

end WP.V5.GenuineChildCut.CuspShortest
end
