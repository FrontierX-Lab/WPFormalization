import Papers.WP.Proof.Geometry.ActualCutCollarSide.ActualFermiHalfCutDomain

/-! The TRUE original primitive SL deck action normalizes the full period1
Fermi angle in the SAME ambient quotient. No PGL/PSL/spin replacement. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.PrimitiveFermiPeriodic
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial Axial.Classification

variable (Gamma : Subgroup SL(2,ℝ)) [IsCancelSMul Gamma ℍ]

/-- Literal SAME group element under the original deck equivalence. -/
def primitiveFermiDeck (c : Classes.Primitive Gamma) : Gamma :=
  (deckEquiv Gamma).symm (Classes.representative Gamma c).deck

theorem primitiveFermiDeck_hyperbolic (c : Classes.Primitive Gamma) :
    2 < |Matrix.trace (primitiveFermiDeck Gamma c : SL(2,ℝ)).val| :=
  representedAxis_hyperbolic Gamma (Classes.representative Gamma c) (primitiveFermiDeck Gamma c)
    ((deckEquiv Gamma).apply_symm_apply (Classes.representative Gamma c).deck).symm

/-- Every INTEGER shift is the original actual SL deck power. -/
theorem actual_primitive_fermi_deck_shift (c : Classes.Primitive Gamma) (n : ℤ) (x : ℍ) :
    actualPrimitiveFermiChart Gamma c ((primitiveFermiDeck Gamma c)^n •x)=
      ((actualPrimitiveFermiChart Gamma c x).1,(actualPrimitiveFermiChart Gamma c x).2+(n:ℝ)) :=
  axialFermiChart_zpow (primitiveFermiDeck Gamma c) (primitiveFermiDeck_hyperbolic Gamma c) n x

/-- The entire ambient projection keeps the original period1 identification. -/
theorem actual_primitive_fermi_projection_integer (c : Classes.Primitive Gamma)
    (n : ℤ) (r theta : ℝ) :
    OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c).symm (r,theta+(n:ℝ)))=
      OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c).symm (r,theta)) := by
  have he : (actualPrimitiveFermiChart Gamma c).symm (r,theta+(n:ℝ))=
      (primitiveFermiDeck Gamma c)^n •(actualPrimitiveFermiChart Gamma c).symm (r,theta) := by
    apply (actualPrimitiveFermiChart Gamma c).injective
    rw [Homeomorph.apply_symm_apply,actual_primitive_fermi_deck_shift,Homeomorph.apply_symm_apply]
  rw [he,OrbitSurface.projection_smul]

/-- The canonical half-open angle is ACTUALLY the same ambient point. -/
theorem actual_primitive_fermi_projection_fract (c : Classes.Primitive Gamma) (r theta : ℝ) :
    OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c).symm (r,Int.fract theta))=
      OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c).symm (r,theta)) := by
  have hh:=actual_primitive_fermi_projection_integer Gamma c (Int.floor theta) r (Int.fract theta)
  rw [Int.fract_add_floor] at hh
  exact hh.symm

/-- The exact deck witness is retained, rather than just orbit equality. -/
theorem actual_primitive_fermi_fract_deck (c : Classes.Primitive Gamma) (r theta : ℝ) :
    (primitiveFermiDeck Gamma c)^(Int.floor theta) •
      (actualPrimitiveFermiChart Gamma c).symm (r,Int.fract theta)=
      (actualPrimitiveFermiChart Gamma c).symm (r,theta) := by
  apply (actualPrimitiveFermiChart Gamma c).injective
  rw [actual_primitive_fermi_deck_shift,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,
    Int.fract_add_floor]

/-- ANY radial set, with no smallness, injectivity, closed-endpoint or
finite-area restriction: the FULL quotient image is its actual period cell. -/
theorem actual_primitive_fermi_period_cell_saturation (c : Classes.Primitive Gamma) (s : Set ℝ) :
    OrbitSurface.projection Gamma '' ((actualPrimitiveFermiChart Gamma c).symm ''
      (s ×ˢ (univ : Set ℝ)))=
      OrbitSurface.projection Gamma '' ((actualPrimitiveFermiChart Gamma c).symm ''
        (s ×ˢ Ico (0:ℝ) 1)) := by
  apply Subset.antisymm
  · rintro _ ⟨x,⟨⟨r,theta⟩,⟨hr,_⟩,rfl⟩,rfl⟩
    exact ⟨(actualPrimitiveFermiChart Gamma c).symm (r,Int.fract theta),
      ⟨(r,Int.fract theta),⟨hr,Int.fract_nonneg theta,Int.fract_lt_one theta⟩,rfl⟩,
        actual_primitive_fermi_projection_fract Gamma c r theta⟩
  · rintro _ ⟨x,⟨⟨r,theta⟩,⟨hr,_⟩,rfl⟩,rfl⟩
    exact ⟨(actualPrimitiveFermiChart Gamma c).symm (r,theta),⟨(r,theta),⟨hr,mem_univ _⟩,rfl⟩,rfl⟩

end WP.V5.Stage1.PrimitiveFermiPeriodic
