import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLiftCoefficientIso
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualRatioMark
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedChartComparison

/-! Complete the comparison on the affine chart containing the actual
retained section, including the original nonreduced marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.AlgebraicGeometry.ActualProjRatio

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

private abbrev α := idealDualCoefficientInclusion (J L) 1
private abbrev β := L.coords.τ
private abbrev u := ratio (A := Γ(Y, L.B.val)) (β L) (α L)
private abbrev j := ι (A := Γ(Y, L.B.val)) (β L) ≫ i L

private theorem j_open : IsOpenImmersion (j L) := by
  let _ := chart_open L
  unfold j
  infer_instance

/-- The other projective open, where the inverse pole coordinate is regular. -/
def reciprocalOpen : (P (σ := σ) (c := c)).Opens :=
  letI := j_open L
  (j L).opensRange

private theorem i_range : letI := chart_open L
    (i L).opensRange = π (σ := σ) (c := c) ⁻¹ᵁ L.B.val := by
  let _ := chart_open L
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (actualIdealDualRelativeProj_chart_isPullback (σ ≫ c).ker L.B).flip
    (⊤ : (Spec Γ(Y, L.B.val)).Opens)
  simp only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange] at h
  simpa only [IsAffineOpen.opensRange_fromSpec] using h

private theorem reciprocal_le :
    L.reciprocalOpen ≤ π (σ := σ) (c := c) ⁻¹ᵁ L.B.val := by
  let _ := chart_open L
  rw [← i_range L]
  rintro _ ⟨x,rfl⟩
  exact ⟨ι (A := Γ(Y, L.B.val)) (β L) x,rfl⟩

/-- The coefficient chart and the reciprocal chart cover the entire
relative projectivization over the chosen affine neighbourhood. -/
theorem two_charts :
    π (σ := σ) (c := c) ⁻¹ᵁ L.B.val ≤ L.coefficientOpen ⊔ L.reciprocalOpen := by
  let _ := chart_open L
  rw [← i_range L]
  rintro _ ⟨x,rfl⟩
  rcases dual_cover (J L) (β L) L.coords.e L.coords.unit
    (show x ∈ (⊤ : (actualAffineIdealDualProj (σ ≫ c).ker L.B).Opens) from trivial) with hx | hx
  · exact Or.inl ⟨x,hx,rfl⟩
  · have hr : x ∈ (ι (A := Γ(Y, L.B.val)) (β L)).opensRange := by
      rw [chart_range]
      exact hx
    obtain ⟨a,rfl⟩ := hr
    exact Or.inr ⟨a,rfl⟩

set_option maxHeartbeats 1900000 in
-- Compare the degree-one ratio on the open immersion with the global coefficient chart.
private theorem j_preimage : j L ⁻¹ᵁ L.coefficientOpen = PrimeSpectrum.basicOpen (u L) := by
  let _ := chart_open L
  rw [j, Scheme.Hom.comp_preimage, coefficientOpen, Scheme.Hom.preimage_image_eq]
  exact ActualProjRatio.preimage (A := Γ(Y, L.B.val)) (β L) (α L)

set_option maxHeartbeats 2600000 in
-- The affine marking is lifted using its actual closed quotient and the explicit pole map.
/-- The comparison extends over the entire reciprocal chart. -/
theorem reciprocalOpen_iso [X.IsSeparated] [IsFinite L.hom] [IsIso (c.app L.B.val)] :
    IsIso (L.hom ∣_ L.reciprocalOpen) := by
  let _ := j_open L
  let _ : IsProper (π (σ := σ) (c := c)) :=
    actualIdealDualRelativeProj_toBase_isProper _
  let _ : IsLocallyNoetherian (P (σ := σ) (c := c)) :=
    LocallyOfFiniteType.isLocallyNoetherian (π (σ := σ) (c := c))
  obtain ⟨ε,hk,he⟩ := dual_mark (J L) (β L) L.coords.e L.coords.unit
  let D := (σ ≫ c) ⁻¹ᵁ L.B.val
  let k := σ.resLE (W L) D le_rfl
  let e := actualClosedMarkAffineQuotientIso (σ ≫ c) L.B
  let z := e.inv ≫ D.ι ≫ σ
  have hz : z ≫ L.hom = Spec.map (CommRingCat.ofHom ε) ≫ j L := by
    have hh : k ≫ (W L).ι = D.ι ≫ σ := Scheme.Hom.resLE_comp_ι _ _
    have h : D.ι ≫ σ ≫ L.hom = actualClosedMarkToAffineProj (σ ≫ c) L.B L.coords.e ≫ i L := by
      rw [← Category.assoc, ← hh, Category.assoc, L.restrict, ← Category.assoc,
        L.coords.lift_mark L.chart]
    dsimp only [z]
    rw [Category.assoc,Category.assoc,h,actualClosedMarkToAffineProj,Category.assoc,
      Iso.inv_hom_id_assoc,he,Category.assoc]
  refine actualMarkedChartComparison L.pole L.hom L.coefficientOpen (j L) (u L)
    L.coefficientOpen_iso L.j_preimage ?_ z ε hz hk
  rw [L.preimage_coefficientOpen]
  apply inf_le_inf_right
  have h := L.hom.preimage_mono L.reciprocal_le
  rw [← Scheme.Hom.comp_preimage, L.contracts] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.ActualMarkedIdealDualLift
