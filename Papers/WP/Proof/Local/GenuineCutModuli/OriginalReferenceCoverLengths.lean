import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceOrderedCutCover
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowReferenceWords

/-! The ordinary ordered cut cover carries its literal original physical
lengths. The same readout is Borel and preserves the ordered box. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 840000
set_option maxRecDepth 3000

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CoreMarking (physicalLength_conjugate)

/-- Physical length on the actual complete marked representation quotient. -/
def originalCompleteMarkedLength {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    (b : Deck R.val) : MarkedClass P → ℝ :=
  Quot.lift (fun ρ => physicalLength (ρ.val.hom b)) (by
    rintro ρ σ ⟨h,hh⟩
    rw [hh b,show h⁻¹*ρ.val.hom b*h = h⁻¹*ρ.val.hom b*(h⁻¹)⁻¹ from by rw [inv_inv],physicalLength_conjugate])

private theorem complete_marked_length_of_move {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} (M : GeometricMarkingGroup P) (C : InversePrecompositionAction P M)
    (b : Deck R.val) (k : MappingClass P M) (ρ : FN.MarkedRepresentation P) :
    originalCompleteMarkedLength b (move P C k (FN.toMarkedClass ρ)) =
      originalMarkedWordLength ρ ((markingWordPermutation M k⁻¹) (referenceWordClass b)) := by
  obtain ⟨a,ha⟩ := Quotient.exists_rep k
  have hk : mappingClassOf P M a = k := ha
  rw [← hk]
  change originalCompleteMarkedLength b (C.action.smul (mappingClassOf P M a) (FN.toMarkedClass ρ)) = _
  rw [C.on_representatives,← map_inv]
  rfl

private theorem complete_marked_lengths_of_word_stabilizer {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} (M : GeometricMarkingGroup P) (C : InversePrecompositionAction P M)
    {r : ℕ} (b : Fin r → Deck R.val) (k : MappingClass P M)
    (hk : k ∈ referenceOrderedTupleStabilizer M b) (p : MarkedClass P) (i : Fin r) :
    originalCompleteMarkedLength (b i) (move P C k p) = originalCompleteMarkedLength (b i) p := by
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep p
  have hρ' : FN.toMarkedClass ρ = p := hρ
  rw [← hρ',complete_marked_length_of_move M C]
  have hK := (referenceOrderedTupleStabilizer M b).inv_mem hk
  have hFix : k⁻¹ • (fun j => referenceWordClass (b j)) = fun j => referenceWordClass (b j) := hK
  exact congrArg (originalMarkedWordLength ρ) (congrFun hFix i)

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {g n r : ℕ} {hg : Stable g n} (S : ClassicalWPTypeSource SB g n hg)
local notation "R" => S.reference.val
local notation "P" => S.referencePeripheral
local notation "M" => S.markingGroup
local notation "K" => MappingClass P M
local instance referenceLengthAction : MulAction K (MarkedClass P) := S.markingAction.action

/-- On the genuine inverse-precomposition action the length is evaluated
on exactly the inverse-transported unoriented reference deck word. -/
theorem originalCompleteMarkedLength_smul_reference_word (b : Deck R) (k : K)
    (ρ : FN.MarkedRepresentation P) :
    originalCompleteMarkedLength b (k • FN.toMarkedClass ρ) =
      originalMarkedWordLength ρ (k⁻¹ • referenceWordClass b) :=
  complete_marked_length_of_move M S.markingAction b k ρ

/-- Ordered physical lengths on the literal original cut cover. -/
def originalReferenceOrderedCutLengths (b : Fin r → Deck S.reference.val) :
    @ReferenceOrderedCutCover Ψ G H A hc SB g n r hg S b → Fin r → ℝ :=
  @referenceOrderedCutLift Ψ G H A hc SB g n r hg S b (Fin r → ℝ)
    (fun (p : @MarkedClass S.reference n S.referencePeripheral) i => originalCompleteMarkedLength (b i) p)
    (fun j p => funext fun i => complete_marked_lengths_of_word_stabilizer M S.markingAction b j.val j.property p i)

/-- Any actual marked representative reads the same physical length in
its prescribed reference slot. -/
theorem originalReferenceOrderedCutLengths_marked (b : Fin r → Deck S.reference.val)
    (p : @MarkedClass S.reference n S.referencePeripheral) (i : Fin r) :
    originalReferenceOrderedCutLengths S b (markedToReferenceOrderedCutCover S b p) i =
      originalCompleteMarkedLength (b i) p := rfl

/-- Open displacement sublevels descend through both genuine geometric
quotients. This makes every ordered physical length Borel on the cover. -/
theorem measurable_originalReferenceOrderedCutLengths (b : Fin r → Deck S.reference.val) :
    Measurable (originalReferenceOrderedCutLengths S b) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_of_Iio
  intro t
  apply IsOpen.measurableSet
  let q₀ : FN.MarkedRepresentation P → MarkedClass P := FN.toMarkedClass
  let q₁ : MarkedClass P → ReferenceOrderedCutCover S b := markedToReferenceOrderedCutCover S b
  have hq₀ : IsQuotientMap q₀ := isQuotientMap_quot_mk
  have hq₁ : IsQuotientMap q₁ := isQuotientMap_markedToReferenceOrderedCutCover S b
  apply (hq₁.comp hq₀).1.isOpen_preimage.mp
  have hEq : (q₁ ∘ q₀) ⁻¹' ((fun q => originalReferenceOrderedCutLengths S b q i) ⁻¹' Iio t) =
      ⋃ z : ℍ, {ρ : FN.MarkedRepresentation P | dist z (ρ.val.hom (b i) • z) < t} := by
    ext ρ
    change originalReferenceOrderedCutLengths S b (markedToReferenceOrderedCutCover S b (FN.toMarkedClass ρ)) i < t ↔ _
    rw [originalReferenceOrderedCutLengths_marked]
    change physicalLength (ρ.val.hom (b i)) < t ↔ _
    have hBelow : BddBelow (range (fun z : ℍ => dist z (ρ.val.hom (b i) • z))) :=
      ⟨0,fun _ ⟨_,hz⟩ => hz ▸ dist_nonneg⟩
    rw [physicalLength,csInf_lt_iff hBelow ⟨_,mem_range_self UpperHalfPlane.I⟩]
    constructor
    · rintro ⟨_,⟨z,rfl⟩,hz⟩
      exact mem_iUnion.mpr ⟨z,hz⟩
    · intro h
      obtain ⟨z,hz⟩ := mem_iUnion.mp h
      exact ⟨_,mem_range_self z,hz⟩
  rw [hEq]
  apply isOpen_iUnion
  intro z
  have hEval : Continuous (fun ρ : Representation S.reference => ρ.hom (b i)) :=
    (continuous_apply (b i)).comp continuous_induced_dom
  exact isOpen_lt (continuous_const.dist ((hEval.comp continuous_subtype_val).smul continuous_const))
    continuous_const

end WP.V5.GenuineChildCut
