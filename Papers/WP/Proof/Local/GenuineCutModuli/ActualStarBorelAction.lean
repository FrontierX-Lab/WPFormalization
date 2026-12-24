import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarBorelMarking

/-! Choose a geometric re-marking in each fibre using its first chart equality. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP.RandomGeometry WP.V5.SourceCuspLabels
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w z



variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {g n : ℕ} {hg : Stable g n}
  (S : ClassicalWPTypeSource SB g n hg)

local notation "X" => MarkedClass S.referencePeripheral
local notation "P" => S.referencePeripheral
local notation "M" => S.markingGroup
local notation "K" => MappingClass P M
local notation "Q" => G.Moduli g n (fun _ => 0)
local instance starMarkedAction : MulAction K X := S.markingAction.action

theorem marked_borel_reference_choice
    (σ : Q → FN.MarkedRepresentation P) (hσ : Measurable σ)
    (hq : ∀ q, S.moduli (FN.toUnmarkedClass (σ q)) = q) :
    ∃ f : X → (M).geometricAut,
      (∀ z, (mappingClassOf P M (f z))⁻¹ • FN.toMarkedClass (σ (S.q z)) = z) ∧
      ∀ b : Deck S.reference.val, Measurable (fun z => (σ (S.q z)).val.hom ((f z).val b)) := by
  classical
  let _ : Countable K := S.sourceMarkingGroup_countable
  obtain ⟨e,he⟩ := exists_surjective_nat K
  have hsur : Surjective (mappingClassOf P M) :=
    QuotientGroup.mk_surjective (s := (M).inner)
  choose f hf using fun i => hsur (e i)
  let τ (z : X) := FN.toMarkedClass (σ (S.q z))
  have hτ : Measurable τ := (show Continuous
    (FN.toMarkedClass : FN.MarkedRepresentation P → X) from continuous_quot_mk).measurable.comp
      (hσ.comp S.q_measurable)
  let w (i : ℕ) (z : X) := (e i)⁻¹ • τ z
  have hW (i : ℕ) : Measurable (w i) :=
    (S.markingAction.continuous (e i)⁻¹).measurable.comp hτ
  let B (i : ℕ) : Set X := {z | w i z = z}
  have hB (i : ℕ) : MeasurableSet (B i) := by
    have hh : B i = {z | S.fn.chart (w i z) = S.fn.chart z} :=
      Set.ext fun _ => S.fn.chart.injective.eq_iff.symm
    rw [hh]
    exact measurableSet_eq_fun (S.fn.chart.continuous.measurable.comp (hW i))
      S.fn.chart.continuous.measurable
  have hAll (z : X) : ∃ i, z ∈ B i := by
    have hq' : forgetMarking P (τ z) = forgetMarking P z := S.moduli.injective (hq (S.q z))
    obtain ⟨k,hk⟩ := (S.markingAction.orbit_fibres _ _).mp hq'
    obtain ⟨i,hi⟩ := he k⁻¹
    exact ⟨i,show (e i)⁻¹ • τ z = z by rw [hi,inv_inv]; exact hk⟩
  let m (z : X) := Nat.find (hAll z)
  have hM (i : ℕ) : MeasurableSet {z : X | m z = i} := by
    have hEq : {z : X | m z = i} = B i \ (⋃ j : Fin i, B j.val) := by
      ext z
      constructor
      · intro hi
        have h := Nat.find_spec (hAll z)
        refine ⟨hi ▸ h,fun h' => ?_⟩
        obtain ⟨j,hj⟩ := mem_iUnion.mp h'
        exact Nat.find_min (hAll z) (hi.symm ▸ j.isLt) hj
      · rintro ⟨hi,hBefore⟩
        have hle : m z ≤ i := Nat.find_min' (hAll z) hi
        refine le_antisymm hle (le_of_not_gt fun hn => ?_)
        exact hBefore (mem_iUnion.mpr ⟨⟨m z,hn⟩,Nat.find_spec (hAll z)⟩)
    rw [hEq]
    exact (hB i).diff (MeasurableSet.iUnion fun j : Fin i => hB j.val)
  refine ⟨fun z => f (m z),fun z => ?_,?_⟩
  · rw [hf]
    exact Nat.find_spec (hAll z)
  intro b
  let F (i : ℕ) (z : X) := (σ (S.q z)).val.hom ((f i).val b)
  have hF (i : ℕ) : Measurable (F i) :=
    (continuous_representation_evaluation S.reference ((f i).val b)).measurable.comp
      (measurable_subtype_coe.comp (hσ.comp S.q_measurable))
  intro U hU
  have hEq : (fun z => F (m z) z) ⁻¹' U = ⋃ i, {z : X | m z = i} ∩ (F i ⁻¹' U) := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨m z,rfl,hz⟩
    · intro hz
      obtain ⟨i,hi,hU⟩ := mem_iUnion.mp hz
      change m z = i at hi
      change F (m z) z ∈ U
      rwa [hi]
  exact hEq.symm ▸ (MeasurableSet.iUnion fun i => (hM i).inter (hF i hU))

end WP.V5.GenuineChildCut
