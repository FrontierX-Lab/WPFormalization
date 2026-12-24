import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionAugmentation
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenNodalFibre

/-! The actual affine mark fibre as an open subscheme of the original family field fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (σ : Y ⟶ X) [IsClosedImmersion σ]
  (U : X.affineOpens) (hU : U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val))

private abbrev W := σ ⁻¹ᵁ U.val
private abbrev R := Γ(Y, W σ U)
private abbrev v := (U.property.preimage σ).fromSpec
private abbrev a := U.property.fromSpec
private abbrev fU := Spec.map (f.appLE (W σ U) U.val hU)

variable {K : Type} [Field K] (i : Spec (CommRingCat.of K) ⟶ Spec (R σ U))

/-- The actual affine field fibre near the closed mark embeds as an open chart
of the original whole family field fibre, over its identical chosen point. -/
theorem actualAffineMarkedFieldFibre_openChart_exists :
    ∃ j : pullback i (fU f σ U hU) ⟶ pullback f (i ≫ v σ U),
      IsOpenImmersion j ∧ j ≫ pullback.snd f (i ≫ v σ U) = pullback.fst i (fU f σ U hU) := by
  let y := i ≫ v σ U
  let u := fU f σ U hU
  let s := pullback.snd i u
  let p := pullback.fst i u
  have hu : u ≫ v σ U = a U ≫ f := (U.property.preimage σ).SpecMap_appLE_fromSpec f U.property hU
  have hs₀ : IsPullback s p (u ≫ v σ U) y := by
    let h := IsPullback.of_hasPullback i u
    have hLimit := pullbackIsPullbackOfCompMono i u (v σ U)
    exact (IsPullback.of_isLimit hLimit).flip
  have hs : IsPullback s p (a U ≫ f) y := by
    rw [← hu]
    exact hs₀
  let j := pullback.lift (s ≫ a U) p ((Category.assoc _ _ _).trans hs.w)
  have hjF : j ≫ pullback.fst f y = s ≫ a U := pullback.lift_fst _ _ _
  have hjS : j ≫ pullback.snd f y = p := pullback.lift_snd _ _ _
  have hOuter : IsPullback s (j ≫ pullback.snd f y) (a U ≫ f) y := by rw [hjS]; exact hs
  have hTop : IsPullback s j (a U) (pullback.fst f y) :=
    IsPullback.of_bot hOuter hjF.symm (IsPullback.of_hasPullback f y)
  refine ⟨j, ?_, hjS⟩
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hTop inferInstance

/-- Actual nodality restricts to the same affine field fibre around the original mark. -/
theorem actualAffineMarkedFieldFibre_atWorstNodal
    (h : AtWorstNodal (pullback.snd f (i ≫ v σ U))) :
    AtWorstNodal (pullback.fst i (fU f σ U hU)) := by
  obtain ⟨j, hj, hp⟩ := actualAffineMarkedFieldFibre_openChart_exists f σ U hU i
  let : IsOpenImmersion j := hj
  rw [← hp]
  exact atWorstNodal_openImmersion _ _ h

end WP.AlgebraicGeometry.MarkedCurves
