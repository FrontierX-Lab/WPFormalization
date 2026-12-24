import Papers.WP.Proof.Tight.JointCuspDominate
import Papers.WP.Proof.Tight.JointCuspFit

/-! Unconditional upper bound on the WP mass of a labelled obstruction cell. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspEstimate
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

open CuspFit

section Marked
include hL

set_option maxHeartbeats 4400000 in
-- Disintegrate the actual WP mass and pull back both child indicators on the same chart.
set_option maxRecDepth 6500 in
-- Use the original chart and its full dependent collection of child boundary lengths.
theorem marked (hS : hS₀) :
    actualWPModuliMeasure g nn (A₀) (CuspCells.region hs k L (i, J)) ≤
      ∫⁻ x, CuspKernel.kernel g i J L x (CuspMask.pieces g i J L x) ∂positiveLengthMeasure := by
  classical
  let l := classicalLift (Deck (R₀).val) (R₀).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  let b : LengthFace nn {r | (A₀) r = 0} :=
    ⟨(A₀), fun r => ⟨fun h => h, fun h => lt_of_le_of_ne ((hA₀) r) (Ne.symm h)⟩⟩
  obtain ⟨E, C, j, F, ι, ht, hCut, hM, hF, hRep, hInt⟩ :=
    CuspDominate.compare W₀ Slices (D) (stable g i J hs) hg₀
      (connected g i J) (CuspShore.euler g i J) l b
  have hJ : CuspBounds.Labelled i J E j := by
    change Nonempty ((CuspAdapted.diagram l (P₀) (E.axis ∘ j)
      (CuspAdapted.simple E j)).Isomorphism (D))
    rw [CuspAdapted.diagram_eq]
    exact hCut
  let M := (S₀).markingGroup
  let _ : Countable (MappingClass (P₀) M) := (S₀).sourceMarkingGroup_countable
  let B := (N₀).family.action (A₀) hA₀
  let G := (N₀).family.coordinates (A₀) hA₀
  let O := (N₀).family.charts (A₀) hA₀
  let e := (N₀).toOriginal (A₀) hA₀
  let S := e ⁻¹' CuspCells.region hs k L (i, J)
  let u := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hreg := CuspCells.region_measurable hs k L hL (i, J)
  have hS' : MeasurableSet S := hreg.preimage e.measurable
  have hu : Measurable u := measurable_const.indicator hS'
  obtain ⟨σ, hσ, hr⟩ := BorderedWP.exists_measurable_mixed_marked_section_of_charts
    (P₀) (A₀) B G O
  let t := CuspChoice.test C B (j 0) σ u
  have hMeas := CuspChoice.measurable C B (j 0) σ u O hσ hu
  have hi := CuspChoice.invariant C B (j 0) σ u
  have hV : (∫⁻ y, u y ∂(N₀).family.measure (A₀) hA₀) =
      actualWPModuliMeasure g nn (A₀) (CuspCells.region hs k L (i, J)) := by
    unfold u
    rw [lintegral_indicator hS', setLIntegral_one]
    exact ((N₀).measure_preserving (A₀) hA₀).measure_preimage hreg.nullMeasurableSet
  rw [← hV, ← one_mul (∫⁻ y, u y ∂(N₀).family.measure (A₀) hA₀)]
  have hor : ((D).orientationStabilizerIndex : ℝ≥0∞) = 1 := by
    rw [CuspShore.orientation, Nat.cast_one]
  rw [← hor]
  refine hInt t hMeas hi u ?_ (fun x => CuspKernel.test g i J L x (CuspMask.pieces g i J L x))
    (fun x => CuspKernel.measurable_test g i J L hs (CuspMask.fits g i J L hs hL x))
    (inherited_nonneg g i J L hL) ?_
  · apply Filter.Eventually.of_forall
    intro z q hq
    rw [← hq]
    exact CuspChoice.total C B (j 0) σ u hr q
  have hUni := CuspNoTie.almost_everywhere (hg₀) Slices (A₀) (hA₀) l E C j
    (show (D).components = 2 from rfl) hCut
  have hU := separated hs L hL Slices E C j
  have hM' := MeasurePreserving.symm F hM
  rw [← hM'.map_eq] at hU hUni
  let _ (c : Fin (D).components) :
      SigmaFinite (positiveCoordinateMeasure ((D).genus c) ((D).boundaryCount c)) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
      rw [positiveCoordinateMeasure_map]
      infer_instance)
  have h' := Measure.ae_ae_of_ae_prod (ae_of_ae_map F.symm.measurable.aemeasurable hU)
  have h'' := Measure.ae_ae_of_ae_prod (ae_of_ae_map F.symm.measurable.aemeasurable hUni)
  filter_upwards [h', h''] with x hx hx'
  filter_upwards [hx, hx'] with z hz hz'
  let q := F.symm (x,z)
  let V := {q | forgetMarking (P₀) (A₀) q ∈ S ∧ CuspChoice.Minimal C B (j 0) q}
  have hq' : t q = V.indicator (fun _ => (1 : ℝ≥0∞)) q :=
    CuspChoice.indicator C B (j 0) σ hr q S (fun _ _ => hz')
  rw [hq']
  by_cases hqV : q ∈ V
  case neg =>
    rw [Set.indicator_of_notMem hqV]
    exact zero_le
  rw [Set.indicator_of_mem hqV]
  have hv := (CuspValue.selection_iff hs i J L hL Slices (hS _ _ _ _ _) E C j hJ F hF x z).mp hqV
  have hl := hv.2.1
  have hleast := CuspShortest.necessary hs i J L _ _ hv
  unfold CuspKernel.test
  rw [ite_eq_left hl]
  rw [Set.indicator_of_mem]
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
  have hmin := (CuspAxisTest.read L hs hL _ ρ).mp
    ((congrArg (CuspShortest.Least hs L (x.val 0)) hX).mp hleast)
  refine (congrArg (fun y => y ∈ Set.pi univ (CuspMask.pieces g i J L x)) hy).mpr ?_
  apply (pieces_iff hs i J L hL Slices hS x τ).mpr
  have hSel : CuspParent.Selected L i ρ (E.axis (j 0)) (x.val 0) :=
    ⟨hmin, hl, waist hs i J E j hJ, fun y hd he => hz ρ hq y hd (ht'.symm.trans he)⟩
  exact ⟨CuspParent.inner_tight L i J g x _ _ _ (ht 0) ρ hSel (τ 0) (hτ 0),
    CuspParent.outer_tight L i J g x _ _ _ (ht 1) ρ hSel (τ 1) (hτ 1)⟩

end Marked

include hL
theorem mass :
    actualWPModuliMeasure g nn (A₀) (CuspCells.region hs k L (i, J)) ≤
      ∫⁻ x : PositiveLengths 1, ENNReal.ofReal
        ((Iic (L i)).indicator (CuspKernel.term g i J L) (x.val 0)) ∂positiveLengthMeasure := by
  obtain ⟨T, hT⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  refine (marked hs i J L hL T (fun a b c u v => (hT a b c u v).2)).trans ?_
  apply lintegral_mono
  intro x
  obtain ⟨hf, he⟩ := CuspKernel.scalar g i J L hs hL (CuspMask.fits g i J L hs hL x)
  dsimp only
  rw [← he, ENNReal.ofReal_toReal hf]

end WP.V5.GenuineChildCut.CuspEstimate
end
