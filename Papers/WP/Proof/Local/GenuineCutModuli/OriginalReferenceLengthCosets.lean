import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceLengthTest

/-! Enumerate the actual ordered physical length tests by distinct orbit
words, or equivalently by the original tuple stabilizer cosets. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 480000

open Set Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {g n r : ℕ} {hg : Stable g n} (S : ClassicalWPTypeSource SB g n hg)
local notation "R" => S.reference.val
local notation "P" => S.referencePeripheral
local notation "M" => S.markingGroup
local notation "K" => MappingClass P M
local notation "J[" b "]" => referenceOrderedTupleStabilizer M b
local notation "C[" b "]" => @ReferenceOrderedCutCover Ψ G H A hc SB g n r hg S b
local notation "ℓ[" b "]" => @originalReferenceOrderedCutLengths Ψ G H A hc SB g n r hg S b
local instance lengthCosetAction : MulAction K (MarkedClass P) := S.markingAction.action

/-- The inverse-marked coset representative reads the length of the
literal word in the corresponding ordered orbit tuple. -/
theorem original_reference_length_coset_readout (b : Fin r → Deck S.reference.val)
    (ρ : @FN.MarkedRepresentation S.reference n S.referencePeripheral) (c : K ⧸ J[b]) :
    (ℓ[b]) (markedToReferenceOrderedCutCover S b (c.out⁻¹ • toMarkedClass ρ)) =
      fun i => originalMarkedWordLength ρ (((referenceOrderedTupleOrbitEquiv M b).symm c).val i) := by
  let z := fun i => referenceWordClass (b i)
  have hOrbit : ((referenceOrderedTupleOrbitEquiv M b).symm c).val = c.out • z := by
    change MulAction.ofQuotientStabilizer K z c = _
    exact (congrArg (MulAction.ofQuotientStabilizer K z) (Quotient.out_eq c)).symm
  funext i
  rw [originalReferenceOrderedCutLengths_marked, originalCompleteMarkedLength_smul_reference_word S, inv_inv, hOrbit]
  rfl

/-- Both enumerations use the original physical cutoff and every
individual nonnegative length test. -/
theorem tsum_original_reference_lengths_eq_cosets
    (b : Fin r → Deck S.reference.val) (ρ : @FN.MarkedRepresentation S.reference n S.referencePeripheral)
    (W : ℝ) (F : (Fin r → ℝ) → ℝ≥0∞) :
    (∑' w : {w : MulAction.orbit K (fun i => referenceWordClass (b i)) //
        ∀ i : Fin r, originalMarkedWordLength ρ (w.val i) ≤ W},
      F (fun i => originalMarkedWordLength ρ (w.val.val i))) =
      ∑' c : K ⧸ J[b], originalReferenceOrderedCutLengthTest S b W F
        (markedToReferenceOrderedCutCover S b (c.out⁻¹ • toMarkedClass ρ)) := by
  classical
  let Words := MulAction.orbit K (fun i => referenceWordClass (b i))
  let B : Set Words := {w | ∀ i, originalMarkedWordLength ρ (w.val i) ≤ W}
  let weight (w : Words) : ℝ≥0∞ := F (fun i => originalMarkedWordLength ρ (w.val i))
  let e := referenceOrderedTupleOrbitEquiv M b
  calc
    _ = ∑' w : Words, B.indicator weight w := tsum_subtype B weight
    _ = ∑' c : K ⧸ J[b], B.indicator weight (e.symm c) := (e.symm.tsum_eq (B.indicator weight)).symm
    _ = _ := by
      apply tsum_congr
      intro c
      let z := markedToReferenceOrderedCutCover S b (c.out⁻¹ • toMarkedClass ρ)
      have hLen : (ℓ[b]) z =
          fun i => originalMarkedWordLength ρ ((e.symm c).val i) :=
        original_reference_length_coset_readout S b ρ c
      let C₀ : Set (C[b]) := {z' | ∀ i, (ℓ[b]) z' i ≤ W}
      change B.indicator weight (e.symm c) = C₀.indicator (F ∘ (ℓ[b])) z
      have hSupport : z ∈ C₀ ↔ e.symm c ∈ B := by
        change (∀ i, (ℓ[b]) z i ≤ W) ↔ _
        rw [hLen]
        rfl
      by_cases h : e.symm c ∈ B
      · rw [indicator_of_mem h, indicator_of_mem (hSupport.mpr h)]
        exact (congrArg F hLen).symm
      · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hSupport.mp h'))]

end WP.V5.GenuineChildCut
