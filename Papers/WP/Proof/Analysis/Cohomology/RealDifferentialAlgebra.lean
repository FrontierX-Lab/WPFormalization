import Papers.WP.Proof.Analysis.Cohomology.ConjugateForms

/-! Real-valued global forms as the actual conjugation-fixed subalgebra.
All differential and product laws are inherited from the same actual tensors. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveRealCohomology
open ProjectiveWedge ProjectiveDeRham

 def realFormAlgebra : Subalgebra ℝ TotalForm :=
  AlgHom.equalizer conjugationEquiv.toAlgHom (AlgHom.id ℝ TotalForm)

 abbrev RealTotalForm := realFormAlgebra

@[simp] theorem real_total_fixed (a : RealTotalForm) : totalConjugation a.val = a.val := a.property

 theorem mem_realFormAlgebra (a : TotalForm) : a ∈ realFormAlgebra ↔ totalConjugation a = a := Iff.rfl

/-- The fixed subalgebra consists precisely of actual real-valued forms, in
all three possibly nonzero degrees and in both original charts. -/
 theorem realFormAlgebra_values (a : TotalForm) : a ∈ realFormAlgebra ↔
    (∀ i z (v : Fin 0 → ℂ), ((a.1.val i).val z v).im = 0) ∧
    (∀ i z (v : Fin 1 → ℂ), ((a.2.1.val i).val z v).im = 0) ∧
    (∀ i z (v : Fin 2 → ℂ), ((a.2.2.val i).val z v).im = 0) := by
  rw [mem_realFormAlgebra]
  change (conjugateForm 0 a.1, conjugateForm 1 a.2.1, conjugateForm 2 a.2.2) = a ↔ _
  rw [← conjugateForm_fixed_iff, ← conjugateForm_fixed_iff, ← conjugateForm_fixed_iff]
  exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg (fun x : TotalForm => x.2.1) h,
    congrArg (fun x : TotalForm => x.2.2) h⟩, fun ⟨h0, h1, h2⟩ => Prod.ext h0 (Prod.ext h1 h2)⟩

 def realParity : RealTotalForm ≃ₐ[ℝ] RealTotalForm where
  toFun a := ⟨parityEquiv a.val, by
    change totalConjugation (parityEquiv a.val) = parityEquiv a.val
    rw [totalConjugation_parity, real_total_fixed]⟩
  invFun a := ⟨parityEquiv a.val, by
    change totalConjugation (parityEquiv a.val) = parityEquiv a.val
    rw [totalConjugation_parity, real_total_fixed]⟩
  left_inv a := Subtype.ext (totalParity_involutive a.val)
  right_inv a := Subtype.ext (totalParity_involutive a.val)
  map_add' a b := Subtype.ext (map_add parityEquiv a.val b.val)
  map_mul' a b := Subtype.ext (map_mul parityEquiv a.val b.val)
  commutes' r := Subtype.ext (parityEquiv.commutes r)

 def realDifferential : RealTotalForm →ₗ[ℝ] RealTotalForm where
  toFun a := ⟨totalDifferential a.val, by
    change totalConjugation (totalDifferential a.val) = totalDifferential a.val
    rw [totalConjugation_differential, real_total_fixed]⟩
  map_add' a b := Subtype.ext (map_add totalDifferential a.val b.val)
  map_smul' r a := Subtype.ext (map_smul totalDifferential r a.val)

/-- Actual real-valued de Rham differential algebra on the same projective line. -/
 def realProjectiveDGA : Cohomology.ParityDifferential ℝ RealTotalForm where
  parity := realParity
  parity_involutive a := Subtype.ext (totalParity_involutive a.val)
  d := realDifferential
  square_zero a := Subtype.ext (totalDifferential_squared a.val)
  odd a := Subtype.ext (totalDifferential_odd a.val)
  leibniz a b := Subtype.ext (totalDifferential_leibniz a.val b.val)

 instance : realProjectiveDGA.EvenCommutes where
  comm a b ha _ := Subtype.ext (total_even_central a.val b.val (congrArg Subtype.val ha))

 abbrev RealProjectiveEvenCohomology := realProjectiveDGA.EvenRing

 instance : CommRing RealProjectiveEvenCohomology := inferInstance
 instance : Algebra ℝ RealProjectiveEvenCohomology := inferInstance
 instance : Module ℝ RealProjectiveEvenCohomology := Algebra.toModule

end WP.Geometry.ProjectiveRealCohomology
