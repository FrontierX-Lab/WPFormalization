import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeChamberRegion
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowReferenceWords
import Papers.WP.Proof.Local.BorderedSource.SingletonCutShoreTransport

/-! The actual inherited child waist and the physical FN parent cuff
have the same signed primitive class and the same based shore comparison. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.Statements WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding WP.V5.Local.MarkedReference
open WP.V5.Local.BorderedSource WP.V5.Local.WordMinimum WP.V5.Local.CoreEndsDictionary WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

variable (R : CofiniteSurfaceGroup) {g n k : ℕ} (P : PeripheralSystem R.val n)
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (E : ReferencePants R P g) (ι : Fin k ↪ Fin (pantsDimension g n))

local notation "Γ" => R.val
local notation "F" => actualReferencePantsCut R l P E
local notation "full" => nativeReferencePSLAxis Γ l ∘ (F).classes
local notation "κ" => (F).classes ∘ ι
local notation "hi" => (F).injective.comp ι.injective
local notation "hs" => fun i : Fin k => (F).simple (ι i)
local notation "hd" => fun (i j : Fin k) h => (F).disjoint (ι i) (ι j) (ι.injective.ne h)
local notation "hf" => actual_reference_native_finite_area R l
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "V" c:max => originalNativeRegluingChamber R l P κ hi hs hd hf c
local notation "U" c:max => CutTree.componentRegion Γ a (V c)
local notation "G" c:max => componentSurface Γ a (V c)
local notation "J" c:max => Subgroup.inclusion (subgroupPSL_le Γ (CutTree.componentStabilizer Γ a (V c)))

/-- The actual based physical axis and its canonical native
representative describe precisely the same signed word. -/
theorem original_adapted_physical_word_eq_native (j : Fin (pantsDimension g n)) :
    pslConjugateOrInverse (E.axis j).deck (full j).deck := by
  have h := original_referenceWordClass_native_axis Γ l (E.axis j)
  apply (referenceWordClass_eq_iff _ _).mp
  change referenceWordClass (E.axis j).deck =
    referenceWordClass (nativeReferencePSLAxis Γ l ((F).classes j)).deck
  rw [(F).class_eq]
  exact h.symm

/-- All retained native curves together with this actual internal
physical cuff remain a simple cut in the same ambient surface. -/
theorem original_adapted_physical_internal_simple (j : Fin (pantsDimension g n))
    (hj : j ∉ range ι) : IsSimpleCut Γ (Fin.snoc a (E.axis j)) := by
  have hA := nativeReferencePSLAxes_simple Γ l κ hs hd
  have hF := nativeReferencePSLAxes_simple Γ l (F).classes (F).simple (F).disjoint
  have hTrace : pslAxisTrace Γ (E.axis j) = pslAxisTrace Γ (full j) :=
    (pslAxisTrace_eq_of_conjugateOrInverse (E.axis j) (full j)
      (original_adapted_physical_word_eq_native R P l E j)).symm
  constructor
  · intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using E.simple j
    | cast i => simpa only [Fin.snoc_castSucc] using hA.1 i
  · intro i d h
    cases i using Fin.lastCases with
    | last =>
      cases d using Fin.lastCases with
      | last => exact (h rfl).elim
      | cast d =>
        rw [Fin.snoc_last,Fin.snoc_castSucc,hTrace]
        exact hF.2 j (ι d) (fun eq => hj ⟨d,eq.symm⟩)
    | cast i =>
      cases d using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last,Fin.snoc_castSucc,hTrace]
        exact hF.2 (ι i) j (fun eq => hj ⟨i,eq⟩)
      | cast d =>
        simp only [Fin.snoc_castSucc]
        exact hA.2 i d (fun eq => h (congrArg Fin.castSucc eq))

/-- An actually inherited complete-child cuff has the original
physical parent's signed primitive in the same ambient deck. -/
theorem original_adapted_inherited_ambient_word (c : Fin (D).components)
    (j : Fin (pantsDimension g n)) (b : PSLAxis (G c)) (d : l.group)
    (hWord : (b.deck : PSL2) = (l.equivalence
      (d * (deckEquiv l.group).symm (Classes.representative l.group ((F).classes j)).deck * d⁻¹) : PSL2)) :
    pslConjugateOrInverse (E.axis j).deck ((J c) b.deck) := by
  apply pslConjugateOrInverse_equivalence.trans (original_adapted_physical_word_eq_native R P l E j)
  refine ⟨l.equivalence d,Or.inl ?_⟩
  apply Subtype.ext
  change (b.deck : PSL2) = ((l.equivalence d * (full j).deck * (l.equivalence d)⁻¹ : Deck Γ) : PSL2)
  rwa [map_mul,map_mul,map_inv] at hWord

end WP.V5.GenuineChildCut
