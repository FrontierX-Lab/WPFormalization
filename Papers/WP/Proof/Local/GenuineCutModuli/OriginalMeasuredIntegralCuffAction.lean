import Papers.WP.Proof.Local.GenuineCutModuli.OriginalIntegralDeckTwist
import Papers.WP.Proof.Local.GenuineCutModuli.PhysicalTwistDeckPowers
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MeasurablePhysicalCuffMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCuffDeformationPeripherals
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeNonseparatingTwist

/-! The primitive integer deck twist acts on the original marked chart
by one exact physical period for each oriented cuff. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.Geometry.HyperbolicModel.Axial

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g}

private def originalReferenceIdentityMarked (P : PeripheralSystem R.val n) : FN.MarkedRepresentation P := by
  let ρ : Representation R := ⟨(Deck R.val).subtype⟩
  have hRange : ρ.hom.range = Deck R.val := Subgroup.range_subtype _
  let hD : DiscreteTopology ρ.hom.range := hRange.symm ▸ R.val.property.1
  let hT : WP.V5.Local.TorsionFree ρ.hom.range := hRange.symm ▸ R.val.property.2
  have hEq : representationImage R ρ hD hT = R.val := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg SetLike.coe hRange
  refine ⟨ρ,Subgroup.subtype_injective _,hD,hT,hEq.symm ▸ R.property,fun _ => Iff.rfl,?_⟩
  exact ⟨Homeomorph.refl ℍ,isotopicToIdentity_refl,fun _ _ => rfl⟩

private theorem physicalAxisTranslation_actual_integral_period {a : PSLAxis R.val}
    (ρ : Representation R) (A : SL(2,ℝ)) (hA : NormalizesImageAxis ρ a.deck A) (m : ℤ) :
    physicalAxisTranslation A (m • physicalLength (ρ.hom a.deck)) = (ρ.hom a.deck)^m := by
  have hAx : IsAxial (ρ.hom a.deck) := by
    let L := physicalLength (ρ.hom a.deck)
    refine ⟨fun s => A • axis s,(isometry_smul ℍ A).comp isometry_axis,L,hA.1,fun s => ?_⟩
    rw [hA.2]
    change (A * diagonal L * A⁻¹) • (A • axis s) = A • axis (s+L)
    simp only [mul_smul,inv_smul_smul,diagonal_axis]
  exact physicalAxisTranslation_zsmul_cuff_period ρ a.deck hAx A hA m

def NativeIntegralCuffWords (i : Fin (pantsDimension g n)) (m : ℤ)
    (f : MulAut (Deck R.val)) : Prop :=
  let a := D.axis i
  let C := D.sides i
  (∀ v : componentStabilizer a C.left, f v.val = v.val) ∧
    ((SeparatingPresentation.{0} C ∧
      ∀ v : componentStabilizer a C.right, f v.val = a.deck^m*v.val*(a.deck^m)⁻¹) ∨
      ∃ S : NonseparatingSides C, NonseparatingPresentation.{0} S ∧
        f S.stableLetter = a.deck^m*S.stableLetter)

private theorem measured_integral_cuff_words_read_actual_twist
    (i : Fin (pantsDimension g n)) (m : ℤ) (f : MulAut (Deck R.val))
    (hWords : NativeIntegralCuffWords (D := D) i m f)
    {L : Fin n → ℝ} (ρ τ : BorderedWP.MarkedRepresentation P L)
    (hτ : τ.val.hom = ρ.val.hom.comp f.toMonoidHom)
    (A : SL(2,ℝ)) (hA : NormalizesImageAxis ρ.val (D.axis i).deck A) :
    BorderedWP.PhysicalTwistRelation D i ρ τ (m • physicalLength (ρ.val.hom (D.axis i).deck)) := by
  obtain ⟨hL,hSides⟩ := hWords
  have hT := physicalAxisTranslation_actual_integral_period ρ.val A hA m
  have hL' (v : componentStabilizer (D.axis i) (D.sides i).left) : τ.val.hom v.val = ρ.val.hom v.val := by
    rw [hτ]
    exact congrArg ρ.val.hom (hL v)
  refine ⟨A,?_⟩
  rcases hSides with hR | ⟨S,hS,hLetter⟩
  · refine Or.inl ⟨hR.1,hA,hL',fun v => ?_⟩
    rw [hT,hτ,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,hR.2 v,map_mul,map_mul,map_inv,map_zpow]
  · refine Or.inr ⟨S,hS,hA,hL',?_⟩
    rw [hT,hτ,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,hLetter,map_mul,map_zpow]

/-- The geometric original marking group contains the exact primitive
period shift on any original cuff in the selected measured reference. -/
theorem exists_original_measured_integral_cuff_action
    (C : MeasurablePhysicalFNCoordinates D (fun _ => 0))
    (Z : BorderedWP.ZeroSliceIdentification P) (M : GeometricMarkingGroup P)
    (B : BorderedWP.InversePrecompositionAction P (fun _ => 0) M)
    (i : Fin (pantsDimension g n)) (m : ℤ) :
    ∃ k : M.geometricAut, NativeIntegralCuffWords (D := D) i m k.val ∧
      ∀ ρ : BorderedWP.MarkedRepresentation P (fun _ => 0),
      C.chart (BorderedWP.move P _ B (mappingClassOf P M k⁻¹) (BorderedWP.toMarkedClass ρ)) =
        borderedFNTwistCoordinate i (C.chart (BorderedWP.toMarkedClass ρ))
          (m • physicalLength (ρ.val.hom (D.axis i).deck)) := by
  let b := originalReferenceIdentityMarked P
  let ρ : BorderedWP.MarkedRepresentation P (fun _ => 0) := ⟨b.val,(Z.admissible_iff b.val).mpr b.property⟩
  let a := D.axis i
  let U := D.sides i
  let t := m • physicalLength (ρ.val.hom a.deck)
  obtain ⟨τ,A,h⟩ := C.physicalTwists ρ i t
  have hRaw : ∃ f : MulAut (Deck R.val),
      NativeIntegralCuffWords (D := D) i m f ∧ τ.val.hom = (Deck R.val).subtype.comp f.toMonoidHom := by
    rcases h with ⟨hSep,hT⟩ | ⟨S,hS,hT⟩
    · obtain ⟨f,hL,hR⟩ := exists_original_separating_integral_deck_twist U hSep m
      refine ⟨f,⟨hL,Or.inl ⟨hSep,hR⟩⟩,?_⟩
      apply separating_hom_eq_of_same_side_values U hSep
      · intro v
        exact (hT.2.1 v).trans (congrArg (fun d : Deck R.val => (d : PSL2)) (hL v).symm)
      · intro v
        have hP := physicalAxisTranslation_actual_integral_period ρ.val A hT.1 m
        change τ.val.hom v.val = (f v.val : PSL2)
        rw [hT.2.2 v,hP,hR v]
        rfl
    · obtain ⟨f,hL,hLetter⟩ := exists_original_nonseparating_integral_deck_twist U S hS m
      refine ⟨f,⟨hL,Or.inr ⟨S,hS,hLetter⟩⟩,?_⟩
      apply nonseparating_hom_eq_of_same_component_values S hS
      · have hP := physicalAxisTranslation_actual_integral_period ρ.val A hT.1 m
        change τ.val.hom S.stableLetter = (f S.stableLetter : PSL2)
        rw [hT.2.2,hP,hLetter]
        rfl
      · intro v
        exact (hT.2.1 v).trans (congrArg (fun d : Deck R.val => (d : PSL2)) (hL v).symm)
  obtain ⟨f,hWords,hτ⟩ := hRaw
  have hParent : PreservesPeripheralLabels P f := by
    have hSide : SeparatingTwistRelation U ρ.val τ.val A t := by
      rcases h with ⟨_,hT⟩ | ⟨S,_,hT⟩
      · exact hT
      · exact cut_side_readout_of_nonseparatingTwistRelation S ρ.val τ.val A t hT
    have hP := physicalAxisTranslation_actual_integral_period ρ.val A hSide.1 m
    intro j
    obtain ⟨d,hD⟩ := original_peripheral_word_conjugates_into_actual_cuff_side P a U (D.simple i) j
    let w := d⁻¹*P.generator j*d
    have hC : ∃ c : Deck R.val, f w = c*w*c⁻¹ := by
      rcases hD with hL | hR
      · refine ⟨1,?_⟩
        apply Subtype.ext
        have hT := hSide.2.1 ⟨w,hL⟩
        rw [hτ] at hT
        change (f w : PSL2) = (w : PSL2) at hT
        simpa only [one_mul,inv_one,mul_one] using hT
      · refine ⟨a.deck^m,?_⟩
        apply Subtype.ext
        have hT := hSide.2.2 ⟨w,hR⟩
        rw [hτ,hP] at hT
        exact hT
    obtain ⟨c,hc⟩ := hC
    refine ⟨f d*c*d⁻¹,?_⟩
    have hd : P.generator j = d*w*d⁻¹ := by dsimp only [w]; group
    rw [hd,map_mul,map_mul,map_inv,hc]
    group
  have hGeom : GeometricMarkingChange P f := by
    obtain ⟨F,hF,hDeck⟩ := τ.property.marking
    refine ⟨hParent,F,hF,fun d z => ?_⟩
    rw [hDeck,hτ]
    rfl
  let p : M.geometricAut := ⟨f,(M.geometric_mem f).mpr hGeom⟩
  refine ⟨p,hWords,fun u => ?_⟩
  let v := (⟨BorderedWP.precompose P (fun _ => 0) p⁻¹ u,B.admissible p⁻¹ u⟩ :
    BorderedWP.MarkedRepresentation P (fun _ => 0))
  have hv : v.val.hom = u.val.hom.comp f.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change u.val.hom ((f⁻¹).symm x) = u.val.hom (f x)
    rfl
  obtain ⟨_,Q,hQ⟩ := C.physicalTwists u i 0
  have hN : NormalizesImageAxis u.val (D.axis i).deck Q := by
    rcases hQ with ⟨_,hh⟩ | ⟨_,_,hh⟩ <;> exact hh.1
  rw [BorderedWP.move,B.on_representatives]
  exact C.actualTwist u v i _ (measured_integral_cuff_words_read_actual_twist i m f hWords u v hv Q hN)

/-- The original integral cuff word acts by the same physical period on
each fixed boundary-length slice of the same reference marking group. -/
theorem original_integral_cuff_words_move_on_bordered_slice
    {L : Fin n → ℝ} (C : MeasurablePhysicalFNCoordinates D L)
    {M : GeometricMarkingGroup P} (B : BorderedWP.InversePrecompositionAction P L M)
    (i : Fin (pantsDimension g n)) (m : ℤ) (k : M.geometricAut)
    (hk : NativeIntegralCuffWords (D := D) i m k.val)
    (ρ : BorderedWP.MarkedRepresentation P L) :
    C.chart (BorderedWP.move P L B (mappingClassOf P M k⁻¹) (BorderedWP.toMarkedClass ρ)) =
      borderedFNTwistCoordinate i (C.chart (BorderedWP.toMarkedClass ρ))
        (m • physicalLength (ρ.val.hom (D.axis i).deck)) := by
  let τ : BorderedWP.MarkedRepresentation P L :=
    ⟨BorderedWP.precompose P L k⁻¹ ρ, B.admissible k⁻¹ ρ⟩
  have hτ : τ.val.hom = ρ.val.hom.comp k.val.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change ρ.val.hom ((k.val⁻¹).symm x) = ρ.val.hom (k.val x)
    rfl
  obtain ⟨_,Q,hQ⟩ := C.physicalTwists ρ i 0
  have hN : NormalizesImageAxis ρ.val (D.axis i).deck Q := by
    rcases hQ with ⟨_,h⟩ | ⟨_,_,h⟩ <;> exact h.1
  rw [BorderedWP.move, B.on_representatives]
  exact C.actualTwist ρ τ i _
    (measured_integral_cuff_words_read_actual_twist i m k.val hk ρ τ hτ Q hN)

end WP.V5.BoundaryRelabelProposal
