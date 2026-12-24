import Papers.WP.Proof.Local.AnnularSecondMoment.MixedCutGeometry
import Papers.WP.Proof.Local.AnnularSecondMoment.MixedCutMean

/-! Transfer the original physical mixed pair sum to the proved Window
bound. One record per physical pair is enough for the upper bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000

universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.Stage1.MixedCarrierWaist
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.CarrierCut WP.V5.CarrierRootedCut WP.V5.BoundedCodes WP.V5.WindowRecords
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable {n : ℕ} (beta : Fin n ≃ ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc)

/-- The leading graph test for one physical carrier with its boundary
catalogue and a distinct exterior waist. -/
def isLeadingPhysicalExteriorPairAtBoundary (W : ℝ) (Y : CarrierImage B hc SP)
    (boundary : Finset B.curves.Primitive) (γ : B.curves.Primitive) : Prop :=
  ∃ r : ℕ, ∃ σ : Window B r W, ∃ c : Fin (descriptor B hc l beta σ).components,
    windowCatalogue B σ = insert γ boundary ∧
    Y.val = (piece B hc l beta σ c).point '' intrinsicInterior (piece B hc l beta σ c).model ∧
    cutAllocationLeadingWithOffset (descriptor B hc l beta σ) {c} 0

/-- The cut contains precisely the actual carrier boundary and the exterior
waist. Existence of a leading ordering makes the physical pair leading. -/
def isLeadingPhysicalExteriorPair (W : ℝ) (Y : CarrierImage B hc SP)
    (γ : B.curves.Primitive) : Prop :=
  isLeadingPhysicalExteriorPairAtBoundary B hc l beta SP W Y
    (boundaryCatalogue B (normalizedPiece B hc l SP Y)) γ

/-- The literal ordered mixed pair class in which the simple waist is a
new exterior edge. A zero physical core fibre can be omitted. -/
def nonleadingPhysicalExteriorPairs (R L : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) :
    Set (CarrierImage B hc SP × B.curves.Primitive) :=
  {a | SimpleTrace B a.2 ∧ B.curves.length a.2 ≤ L ∧
    Disjoint (B.curves.trace a.2) a.1.val ∧
    a.2 ∉ boundaryCatalogue B (normalizedPiece B hc l SP a.1) ∧
    physicalCarrierFibre B hc h SP R j f a.1 ≠ 0 ∧
    ¬isLeadingPhysicalExteriorPair B hc l beta SP (max (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) L) a.1 a.2}

/-- The actual unnormalized mixed pair weight, expressed before cutting. -/
def physicalExteriorNonleadingSum (R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a : nonleadingPhysicalExteriorPairs B hc h l beta SP R L j f,
    physicalCarrierFibre B hc h SP R j f a.val.1 * q (B.curves.length a.val.2)

private abbrev MixedWindowIndex (M : ℕ) (W : ℝ) :=
  Σ r : Fin (M+4), Σ σ : Window B r.val W, Fin (descriptor B hc l beta σ).components × Fin r.val

private def windowIndexValue (M : ℕ) (W R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞)
    (p : MixedWindowIndex B hc l beta M W) : ℝ≥0∞ :=
  let σ := p.2.1
  let c := p.2.2.1
  let e := p.2.2.2
  if MixedNonleadingEligible (descriptor B hc l beta σ) M c e then
    actualFibre R j f (actualComponentCoreGroup B hc h l
      (nativeTuple B hc l σ) (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ)
      (nativeTuple_disjoint B hc l σ) beta c) * q (B.curves.length (σ.val e)) else 0

/-- Every nonzero physical pair in this stratum has a distinct actual
cut readout retaining the same physical root weight and marked length.
Its sum is bounded by the union of the proved ordered windows. -/
theorem physical_exterior_nonleading_sum_le_windows
    (R L : ℝ) (hR : 0 ≤ R) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (q : ℝ → ℝ≥0∞) :
    let M := WP.V5.NativeRootBudget.rootCap R j
    let W := max (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) L
    physicalExteriorNonleadingSum B hc h l beta SP R L j f q ≤
      ∑ r : Fin (M+4),∑' σ : Window B r.val W, mixedWindowSum B hc h l beta M R j f q σ := by
  intro M W
  let O := nonleadingPhysicalExteriorPairs B hc h l beta SP R L j f
  let K := MixedWindowIndex B hc l beta M W
  let value := windowIndexValue B hc h l beta M W R j f q
  have hReadout (a : O) :
      ∃ b : K, ((piece B hc l beta b.2.1 b.2.2.1).point ''
          intrinsicInterior (piece B hc l beta b.2.1 b.2.2.1).model) = a.val.1.val ∧
        b.2.1.val b.2.2.2 = a.val.2 ∧
        value b = physicalCarrierFibre B hc h SP R j f a.val.1 * q (B.curves.length a.val.2) := by
    obtain ⟨hs,hLen,hOutside,hNew,hActive,hLead⟩ := a.property
    obtain ⟨r,hr,σ,c,e,hCat,he,hY,hCap,hNot,hCover,hFibre⟩ :=
      nonzero_exterior_waist_has_bounded_window B hc h l beta SP R L hR j f hf a.val.1 a.val.2
        hs hLen hOutside hNew hActive
    have hE : MixedNonleadingEligible (descriptor B hc l beta σ) M c e :=
      ⟨hCap,hNot,hCover,fun h => hLead ⟨r,σ,c,hCat,hY,h⟩⟩
    let t : K := ⟨⟨r,by omega⟩,σ,c,e⟩
    refine ⟨t,hY.symm,he,?_⟩
    change (if MixedNonleadingEligible _ _ _ _ then _ else 0) = _
    rw [ite_eq_left hE,hFibre,he]
  let pick (a : O) := (hReadout a).choose
  have hPick (a : O) := (hReadout a).choose_spec
  have hinj : Function.Injective pick := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      let image (z : K) :=
        (piece B hc l beta z.2.1 z.2.2.1).point '' intrinsicInterior (piece B hc l beta z.2.1 z.2.2.1).model
      exact (hPick a).1.symm.trans ((congrArg image hab).trans (hPick b).1)
    · let waist (z : K) := z.2.1.val z.2.2.2
      exact (hPick a).2.1.symm.trans ((congrArg waist hab).trans (hPick b).2.1)
  let eq := Equiv.ofInjective pick hinj
  calc
    _ = ∑' b : Set.range pick, value b.val := by
      unfold physicalExteriorNonleadingSum
      calc
        _ = ∑' a : O, value (eq a).val := tsum_congr (fun a => (hPick a).2.2.symm)
        _ = _ := eq.tsum_eq (fun b => value b.val)
    _ ≤ ∑' b : K,value b := by
      rw [tsum_subtype (Set.range pick) value]
      apply ENNReal.tsum_le_tsum
      intro b
      by_cases hb : b ∈ Set.range pick
      · rw [indicator_of_mem hb]
      · rw [indicator_of_notMem hb]
        exact bot_le
    _ = _ := by
      rw [ENNReal.tsum_sigma',tsum_fintype]
      apply Finset.sum_congr rfl
      intro r _
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro σ
      rw [tsum_fintype]
      rfl

end WP.V5.Stage1.MixedCarrierWaist
