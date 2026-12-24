import Papers.WP.Proof.Local.GenuineCutModuli.ActualOriginalComplementOrbit

/-! Ordered reference words on arbitrary marked complements, independent of the section. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut
open WP WP.External WP.External.HyperbolicPacking WP.V5.Local.Statements
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking

variable {R : CofiniteSurfaceGroup} {n r : ℕ} {P : PeripheralSystem R.val n}
  (M : GeometricMarkingGroup P) {L : Fin n → ℝ} (b : Fin r → Deck R.val)
local notation "K" => MappingClass P M
local notation "z₀" => fun i => referenceWordClass (b i)
local notation "Words" => MulAction.orbit K z₀

def positiveOrderedWordTest (F : (Fin r → ℝ) → ℝ≥0∞) :
    BorderedWP.Moduli P L → ℝ≥0∞ :=
  Quot.lift (fun ρ : BorderedWP.MarkedRepresentation P L =>
    ∑' w : Words, F (fun i => referenceWordLength ρ (w.val i))) (by
    intro ρ σ h
    obtain ⟨a, ha, u, hu⟩ := h
    let A : M.geometricAut := ⟨a, (M.geometric_mem a).mpr ha⟩
    let k := mappingClassOf P M A
    let shift (d : K) (w : Words) : Words := ⟨d • w.val, by
      obtain ⟨g, hg⟩ := w.property
      exact ⟨d * g, (mul_smul d g (fun i => referenceWordClass (b i))).trans
        (congrArg (fun v => d • v) hg)⟩⟩
    let e : Words ≃ Words := {
      toFun := shift k
      invFun := shift k⁻¹
      left_inv := fun v => Subtype.ext (inv_smul_smul k v.val)
      right_inv := fun v => Subtype.ext (smul_inv_smul k v.val) }
    have hword (q : ReferenceWordClass R.val) :
        referenceWordLength σ q = referenceWordLength ρ (k • q) := by
      obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      change physicalLength (σ.val.hom d) = physicalLength (ρ.val.hom (a d))
      rw [hu]
      simpa only [inv_inv] using physicalLength_conjugate (ρ.val.hom (a d)) u⁻¹
    symm
    refine Eq.trans ?_ (e.tsum_eq (fun w => F (fun i => referenceWordLength ρ (w.val i))))
    exact tsum_congr fun w => congrArg F (funext fun i => hword (w.val i)))

theorem positive_ordered_word_readout (F : (Fin r → ℝ) → ℝ≥0∞)
    (ρ : BorderedWP.MarkedRepresentation P L) :
    positiveOrderedWordTest M b F (BorderedWP.toModuli ρ) =
      ∑' w : Words, F (fun i => referenceWordLength ρ (w.val i)) := rfl

variable {g : ℕ} {D : ReferencePants R P g}
  (C : MeasurablePhysicalFNCoordinates D L) (B : BorderedWP.InversePrecompositionAction P L M)
  (j : Fin r ↪ Fin (pantsDimension g n))

theorem positive_ordered_coset_readout (F : (Fin r → ℝ) → ℝ≥0∞)
    (x : BorderedWP.MarkedClass P L) :
    let d := fun i => (D.axis (j i)).deck
    positiveOrderedWordTest M d F (BorderedWP.forgetMarking P L x) =
      ∑' c : K ⧸ referenceOrderedTupleStabilizer M d,
        F (fun i => (C.chart (BorderedWP.move P _ B c.out⁻¹ x)).val.1 (j i)) := by
  let d := fun i => (D.axis (j i)).deck
  let e := referenceOrderedTupleOrbitEquiv M d
  let z := fun i => referenceWordClass (d i)
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep x
  have hx : BorderedWP.toMarkedClass ρ = x := hρ
  rw [← hx]
  change positiveOrderedWordTest M d F (BorderedWP.toModuli ρ) = _
  rw [positive_ordered_word_readout, ← e.symm.tsum_eq
    (fun w => F (fun i => referenceWordLength ρ (w.val i)))]
  refine tsum_congr fun c => congrArg F (funext fun i => ?_)
  have hOrbit : (e.symm c).val = c.out • z := by
    change MulAction.ofQuotientStabilizer K z c = _
    exact (congrArg (MulAction.ofQuotientStabilizer K z) (Quotient.out_eq c)).symm
  let _ := M.inner_normal
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective c.out
  have hm : mappingClassOf P M a = c.out := ha
  rw [hOrbit, ← hm, ← map_inv, BorderedWP.move, B.on_representatives, C.actualLength]
  rfl

end WP.V5.GenuineChildCut
