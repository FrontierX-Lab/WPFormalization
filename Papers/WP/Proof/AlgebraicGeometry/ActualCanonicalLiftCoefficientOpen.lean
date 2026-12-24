import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualEvaluationOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalPoleRelativeLift

/-! The whole preimage of the coefficient chart of the global lift is
exactly the original punctured pole neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves.ActualMarkedIdealDualLift

variable {S X Y : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    {σ : S ⟶ X} [IsClosedImmersion σ] {c : X ⟶ Y} [IsClosedImmersion (σ ≫ c)]
    (L : ActualMarkedIdealDualLift σ c)

private abbrev W := c ⁻¹ᵁ L.B.val
private abbrev V := W L ⊓ actualSectionComplement σ
private abbrev J := (σ ≫ c).ker.ideal L.B
private abbrev P := actualIdealDualRelativeProj (σ ≫ c).ker
private abbrev π := actualIdealDualRelativeProj_toBase (σ ≫ c).ker
private abbrev i := colimit.ι (actualAffineIdealDualProjDiagram (σ ≫ c).ker) L.B
private abbrev O := actualEvaluationOpen (A := Γ(Y, L.B.val))
  (idealDualCoefficientInclusion (J L) 1)

private theorem chart_open : IsOpenImmersion (i L) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (actualIdealDualRelativeProj_chart_isPullback (σ ≫ c).ker L.B).flip inferInstance

/-- The coefficient chart, viewed as an open of the actual global relative Proj. -/
def coefficientOpen : (P (σ := σ) (c := c)).Opens :=
  letI := chart_open L
  i L ''ᵁ O L

/-- Every point in the punctured pole neighbourhood maps to the coefficient chart. -/
theorem off_coefficient : V L ≤ L.hom ⁻¹ᵁ L.coefficientOpen := by
  have h : (V L).ι ≫ L.hom = L.coords.offMap ≫ i L := by
    let k : V L ≤ W L := inf_le_left
    rw [← X.homOfLE_ι k, Category.assoc, L.restrict, ← Category.assoc, L.off]
  let _ := chart_open L
  have h' : ((V L).ι ≫ L.hom) ⁻¹ᵁ L.coefficientOpen = ⊤ := by
    rw [h, Scheme.Hom.comp_preimage, coefficientOpen, Scheme.Hom.preimage_image_eq]
    unfold ActualMarkSimplePole.DualCoordinates.offMap
    rw [Scheme.Hom.comp_preimage, O, actualSymmetricProjEvaluation_open]
    · rfl
    · rw [L.coords.off_coeff, map_one]
  intro x hx
  exact show (⟨x,hx⟩ : (V L).toScheme) ∈ ((V L).ι ≫ L.hom) ⁻¹ᵁ L.coefficientOpen
    by rw [h']; exact trivial

/-- Scheme-theoretically the original mark misses the coefficient chart. -/
theorem mark_off_coefficient : (σ ≫ L.hom) ⁻¹ᵁ L.coefficientOpen = ⊥ := by
  let _ := chart_open L
  let D := (σ ≫ c) ⁻¹ᵁ L.B.val
  have hD : D = ⊤ := L.covers
  let k := σ.resLE (W L) D le_rfl
  have hk : k ≫ (W L).ι = D.ι ≫ σ := Scheme.Hom.resLE_comp_ι _ _
  have h : D.ι ≫ σ ≫ L.hom =
      actualClosedMarkToAffineProj (σ ≫ c) L.B L.coords.e ≫ i L := by
    rw [← Category.assoc, ← hk, Category.assoc, L.restrict, ← Category.assoc,
      L.coords.lift_mark L.chart]
  have h' : (D.ι ≫ σ ≫ L.hom) ⁻¹ᵁ L.coefficientOpen = ⊥ := by
    rw [h, Scheme.Hom.comp_preimage, coefficientOpen, Scheme.Hom.preimage_image_eq,
      actualClosedMarkToAffineProj, Scheme.Hom.comp_preimage, O,
      actualIdealDualCanonicalMark_off_coefficient]
    rfl
  apply bot_unique
  intro x hx
  let z : D.toScheme := ⟨x, by rw [hD]; exact trivial⟩
  have hz : z ∈ (D.ι ≫ σ ≫ L.hom) ⁻¹ᵁ L.coefficientOpen := hx
  rw [h'] at hz
  exact False.elim hz

/-- The preimage of the actual coefficient chart on the original total space. -/
theorem preimage_coefficientOpen :
    L.hom ⁻¹ᵁ L.coefficientOpen = (c ⁻¹ᵁ L.B.val) ⊓ actualSectionComplement σ := by
  refine le_antisymm ?_ L.off_coefficient
  intro x hx
  constructor
  · obtain ⟨z,_,hz⟩ := hx
    change i L z = L.hom x at hz
    change c x ∈ L.B.val
    have he := congrArg (fun a : X ⟶ Y => a x) L.contracts
    rw [← he, Scheme.Hom.comp_apply, ← hz, ← Scheme.Hom.comp_apply,
      (actualIdealDualRelativeProj_chart_isPullback (σ ≫ c).ker L.B).w]
    change _ ∈ (L.B.val : Set Y)
    rw [L.B.property.range_fromSpec.symm]
    exact Set.mem_range_self _
  · rintro ⟨y,rfl⟩
    change y ∈ (σ ≫ L.hom) ⁻¹ᵁ L.coefficientOpen at hx
    rw [L.mark_off_coefficient] at hx
    exact hx

end WP.AlgebraicGeometry.MarkedCurves.ActualMarkedIdealDualLift
