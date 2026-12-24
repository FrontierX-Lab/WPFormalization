import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ContinuousAxialPhysicalTranslation

/-! Integer deck powers in the original directed cut tree use exactly
integer multiples of the primitive physical period. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open scoped MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier (IsAxial)

/-- The continuous original physical translation at an integer period
equals the corresponding power of the actual primitive deck element. -/
theorem actualAxialPhysicalTranslation_zsmul_period (g : AxialPSL) (m : ℤ) :
    actualAxialPhysicalTranslation g (m • physicalLength g.val) = g.val^m := by
  let h : Multiplicative ℝ →* PSL2 :=
    { toFun := fun t => actualAxialPhysicalTranslation g t.toAdd
      map_one' := actualAxialPhysicalTranslation_zero g
      map_mul' := fun t s => actualAxialPhysicalTranslation_add g t.toAdd s.toAdd }
  have hMap := map_zpow h (Multiplicative.ofAdd (physicalLength g.val)) m
  change actualAxialPhysicalTranslation g (m • physicalLength g.val) =
    (actualAxialPhysicalTranslation g (physicalLength g.val))^m at hMap
  rwa [actualAxialPhysicalTranslation_period] at hMap

/-- In any exact frame of the original marked cuff the same primitive
integer turn has its literal full physical length. -/
theorem physicalAxisTranslation_zsmul_cuff_period
    {R : CofiniteSurfaceGroup} (ρ : Representation R) (d : Deck R.val)
    (hAx : IsAxial (ρ.hom d)) (A : SL(2,ℝ)) (hNorm : NormalizesImageAxis ρ d A) (m : ℤ) :
    physicalAxisTranslation A (m • physicalLength (ρ.hom d)) = (ρ.hom d)^m := by
  let g : AxialPSL := ⟨ρ.hom d,hAx⟩
  exact (actualAxialPhysicalTranslation_eq_of_frame g A hNorm.2 _).symm.trans
    (actualAxialPhysicalTranslation_zsmul_period g m)

end WP.V5.BoundaryRelabelProposal
