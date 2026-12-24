import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginTwistBreakingModel
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginSeparatingContactDefect
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalTwistWordVariation

/-! Nonzero contact witnesses arise on the actual marked separating twist when three original
contact words are fixed and the fourth lies in the moving chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.BoundaryRelabelProposal WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

set_option maxHeartbeats 2400000 in
-- The model and the witness use the same physical cuff translation and deck words in the FN chart.
/-- An actual separating deformation gives a nonzero contact determinant when it fixes the
three indicated original contact words and moves the fourth site transversely. -/
theorem actual_origin_four_contact_breaking_fn_twist {R : CofiniteSurfaceGroup}
    {n g : ℕ} {P : PeripheralSystem R.val n} {D : ReferencePants R P g}
    (F : ClassicalFNCoordinates D) (i : Fin (pantsDimension g n))
    (hSep : SeparatingPresentation.{0} (D.sides i)) (ρ : MarkedRepresentation P)
    (C Q : SL(2, ℝ)) (hC : NormalizesImageAxis ρ.val (D.axis i).deck C)
    (o : Fin n)
    (hOriginLeft : P.generator o ∈ componentStabilizer (D.axis i) (D.sides i).left)
    (hOrigin : ρ.val.hom (P.generator o) =
      (QuotientGroup.mk (C * Q * unipotent 1 * (C * Q)⁻¹) : PSL2))
    (d : Fin 3 → componentStabilizer (D.axis i) (D.sides i).left)
    (e : componentStabilizer (D.axis i) (D.sides i).right)
    (M : Fin 3 → SL(2, ℝ)) (B : SL(2, ℝ))
    (hLeft : ∀ k, (QuotientGroup.mk (M k) : PSL2) =
      (QuotientGroup.mk Q⁻¹ : PSL2) * (QuotientGroup.mk C⁻¹ : PSL2) *
        (ρ.val.hom (d k).val)⁻¹ * (QuotientGroup.mk C : PSL2))
    (hRight : (QuotientGroup.mk B : PSL2) =
      (QuotientGroup.mk C⁻¹ : PSL2) * (ρ.val.hom e.val)⁻¹ * (QuotientGroup.mk C : PSL2))
    (h01 : originKleinPole (M 0) ≠ originKleinPole (M 1))
    (h02 : originKleinPole (M 0) ≠ originKleinPole (M 2))
    (h12 : originKleinPole (M 1) ≠ originKleinPole (M 2))
    (a b c : ℝ) (hPos : 0 < a + c) (hMove : Q⁻¹ 1 0 * B 0 1 ≠ 0)
    (hContact : ∀ k, originKleinDecoration (M k) =
      a + b * (originKleinPole (M k)).re + c * (originKleinPole (M k)).im) :
    let word := Fin.snoc (fun k : Fin 3 => (d k).val) e.val
    ∃ (t : ℝ) (σ : MarkedRepresentation P) (N : Fin 4 → SL(2, ℝ)),
      (F.chart (toMarkedClass σ)).val = ((F.chart (toMarkedClass ρ)).val.1,
        fun j => (F.chart (toMarkedClass ρ)).val.2 j + if j = i then t else 0) ∧
      σ.val.hom (P.generator o) =
        (QuotientGroup.mk (C * Q * unipotent 1 * (C * Q)⁻¹) : PSL2) ∧
      (∀ k, (QuotientGroup.mk (N k) : PSL2) =
        (QuotientGroup.mk Q⁻¹ : PSL2) * (QuotientGroup.mk C⁻¹ : PSL2) *
          (σ.val.hom (word k))⁻¹ * (QuotientGroup.mk C : PSL2)) ∧
      actualOriginFourContactDefect N ≠ 0 := by
  intro word
  have hMin := mul_ne_zero (mul_ne_zero
    (actual_origin_nonzero_lower_row_minor_of_distinct_poles _ _ h01)
    (actual_origin_nonzero_lower_row_minor_of_distinct_poles _ _ h02))
    (actual_origin_nonzero_lower_row_minor_of_distinct_poles _ _ h12)
  obtain ⟨t,ht⟩ := actual_origin_separating_twist_fourth_contact_breaks M Q B a b c
    hMin hPos hMove hContact
  obtain ⟨σ,hσ,_⟩ := F.physicalTwists ρ i t
  have hRel : SeparatingTwistRelation (D.sides i) ρ.val σ.val C t := by
    obtain ⟨A,hA | ⟨V,_⟩⟩ := hσ
    · have hTw := hA.2
      have he := actual_twist_translation_eq_of_normalizations A C _ hC.1
        (hTw.1.2.symm.trans hC.2) t
      refine ⟨hC,hTw.2.1,fun k => ?_⟩
      rw [←he]
      exact hTw.2.2 k
    · exact (hSep.1 V.stableLetter V.sideImage).elim
  let V := Q⁻¹ * diagonal t * B * (diagonal t)⁻¹
  let N : Fin 4 → SL(2, ℝ) := Fin.snoc M V
  refine ⟨t,σ,N,F.actualTwist ρ σ i t hσ,
    (hRel.2.1 ⟨P.generator o,hOriginLeft⟩).trans hOrigin,?_,ht⟩
  intro k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp only [N,word,Fin.snoc_last]
    rw [hRel.2.2,physicalAxisTranslation]
    change (QuotientGroup.mk (Q⁻¹ * diagonal t * B * (diagonal t)⁻¹) : PSL2) = _
    simp only [QuotientGroup.mk_mul,QuotientGroup.mk_inv,hRight]
    group
  · simp only [N,word,Fin.snoc_castSucc,hRel.2.1]
    exact hLeft j

end WP.V5.Brownian.BC
