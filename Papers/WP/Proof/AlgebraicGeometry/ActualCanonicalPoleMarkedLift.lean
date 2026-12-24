import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalPoleProjectiveLift
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualPoleSpecialization

/-! On the retained neighbourhood the projective lift is over the
original contraction and sends the original mark to the quotient mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves.ActualMarkSimplePole.DualCoordinates

variable {S X Y : Scheme.{0}} {σ : S ⟶ X} [IsClosedImmersion σ]
    {c : X ⟶ Y} {B : Y.affineOpens} {s : ActualMarkSimplePole σ (c ⁻¹ᵁ B.val)}
    (P : DualCoordinates c B s)

private abbrev W := c ⁻¹ᵁ B.val
private abbrev V := W (c := c) (B := B) ⊓ actualSectionComplement σ
private abbrev Z := (σ ≫ c) ⁻¹ᵁ B.val
private abbrev b : V (σ := σ) (c := c) (B := B) ≤ c ⁻¹ᵁ B.val := inf_le_left
private abbrev markIn : Z (σ := σ) (c := c) (B := B) ≤ σ ⁻¹ᵁ s.U.val :=
  fun x _ => s.covers (Set.mem_range_self x)
private abbrev π := actualAffineIdealDualProj_toBase (σ ≫ c).ker B ≫ B.property.fromSpec

omit [IsClosedImmersion σ] in
private theorem lineOver {U : X.Opens} (h : U ≤ c ⁻¹ᵁ B.val)
    (l : Module.Dual Γ(Y, B.val) ((σ ≫ c).ker.ideal B) →ₛₗ[(c.appLE B.val U h).hom] Γ(X, U))
    (hl : Submodule.span Γ(X, U) (Set.range l) = ⊤) :
    (U.toSpecΓ ≫ actualSymmetricProjEvaluation _ l hl (LinearEquiv.refl _ _)) ≫
      π (σ := σ) (c := c) (B := B) = U.ι ≫ c := by
  unfold π actualAffineIdealDualProj_toBase
  rw [Category.assoc, ← Category.assoc (actualSymmetricProjEvaluation _ _ _ _),
    actualSymmetricProjEvaluation_over, ← Category.assoc]
  change (U.toSpecΓ ≫ Spec.map (c.appLE B.val U h)) ≫ B.property.fromSpec = _
  rw [Scheme.Opens.toSpecΓ_SpecMap_appLE, Category.assoc, IsAffineOpen.toSpecΓ_fromSpec,
    Scheme.Hom.resLE_comp_ι]

/-- The local projective lift lies over the original contraction. -/
theorem lift_over {w : (c ⁻¹ᵁ B.val).toScheme ⟶ actualAffineIdealDualProj (σ ≫ c).ker B}
    (hw : X.homOfLE s.inside ≫ w = P.chartMap)
    (hw' : X.homOfLE (b (σ := σ) (c := c) (B := B)) ≫ w = P.offMap) :
    w ≫ π (σ := σ) (c := c) (B := B) = (c ⁻¹ᵁ B.val).ι ≫ c := by
  apply actualTwoOpenComparison_ext s.inside (b (σ := σ) (c := c) (B := B)) ?_
  · rw [← Category.assoc, hw, Scheme.homOfLE_ι_assoc]
    exact lineOver s.inside P.chart P.chart_span
  · rw [← Category.assoc, hw', Scheme.homOfLE_ι_assoc]
    exact lineOver inf_le_left P.off P.off_span
  · intro x hx
    by_cases h : x ∈ Set.range σ
    · exact Or.inl (s.covers h)
    · exact Or.inr ⟨hx,h⟩

variable [IsClosedImmersion (σ ≫ c)]

set_option maxHeartbeats 1900000 in
-- Specialize in the exact quotient of the original closed retained mark.
/-- The value at the section is the scheme-theoretic quotient marking. -/
theorem chartMap_mark :
    σ.resLE s.U.val _ (markIn (s := s)) ≫ P.chartMap =
      actualClosedMarkToAffineProj (σ ≫ c) B P.e := by
  let D := Z (σ := σ) (c := c) (B := B)
  let I := (σ ≫ c).ker.ideal B
  let f := σ.appLE s.U.val D (markIn (s := s))
  let γ := (actualClosedMarkAffineQuotient (σ ≫ c) B).toRingHom
  have hf : f.hom.comp (onChart c B s) = γ.comp (Ideal.Quotient.mk I) := by
    ext r
    rw [RingHom.comp_apply γ]
    change (c.appLE B.val s.U.val s.inside ≫ f) r =
      actualClosedMarkAffineQuotient (σ ≫ c) B (Ideal.Quotient.mk I r)
    rw [actualClosedMarkAffineQuotient_mk, Scheme.Hom.appLE_comp_appLE]
    exact ConcreteCategory.congr_hom (σ ≫ c).app_eq_appLE.symm r
  have ht : f s.t = 0 := by
    have h : s.t ∈ σ.ker.ideal s.U := s.generator.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    rw [σ.ker_apply, RingHom.mem_ker] at h
    change σ.app s.U.val s.t = 0 at h
    unfold f Scheme.Hom.appLE
    rw [CommRingCat.comp_apply, h, map_zero]
  have hc (r : Γ(Y, B.val)) : f (P.chart (idealDualCoefficientInclusion I r)) = 0 := by
    rw [P.chart_coeff, map_mul, ht, mul_zero]
  have hp : f (P.chart P.τ) = 1 := by
    rw [P.chart_pole, map_add, map_one, map_mul, ht, zero_mul, add_zero]
  have he := actualIdealDualPole_specialization I P.τ P.e P.unit (onChart c B s) P.chart
    P.chart_span f.hom γ hf hc hp
  unfold chartMap actualClosedMarkToAffineProj
  rw [← Category.assoc, ← Scheme.Opens.toSpecΓ_SpecMap_appLE, Category.assoc]
  exact congrArg (D.toSpecΓ ≫ ·) he

/-- The glued map sends the actual section to the original quotient marking. -/
theorem lift_mark {w : (c ⁻¹ᵁ B.val).toScheme ⟶ actualAffineIdealDualProj (σ ≫ c).ker B}
    (hw : X.homOfLE s.inside ≫ w = P.chartMap) :
    σ.resLE (c ⁻¹ᵁ B.val) ((σ ≫ c) ⁻¹ᵁ B.val) le_rfl ≫ w =
      actualClosedMarkToAffineProj (σ ≫ c) B P.e := by
  have h : σ.resLE (c ⁻¹ᵁ B.val) ((σ ≫ c) ⁻¹ᵁ B.val) le_rfl =
      σ.resLE s.U.val _ (markIn (s := s)) ≫ X.homOfLE s.inside := by
    apply (cancel_mono (c ⁻¹ᵁ B.val).ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι]
  rw [h, Category.assoc, hw, P.chartMap_mark]

end WP.AlgebraicGeometry.MarkedCurves.ActualMarkSimplePole.DualCoordinates
