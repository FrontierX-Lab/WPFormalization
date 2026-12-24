import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeMarkedEtaleChartLift
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeNodalMarkNormalization

/-! The actual original section becomes the marked section of the relative standard affine node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry

/-- A common relative node diagram through the actual original section gives an étale marked
standard node chart over an actual affine étale neighbourhood of the original base point. -/
theorem actualRelativeMarkedStandardNodeChart_exists
    {D : Type} [CommRing D] {S X Y : Scheme}
    (f : X ⟶ S) (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)
    (h : D) (j : Spec (CommRingCat.of D) ⟶ S) [Etale j]
    (left : Y ⟶ X) [Etale left]
    (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing D h))) [Etale right]
    (hGround : left ≫ f = right ≫ relativeAffineNodeProjection h ≫ j)
    (s : S) (y : Y) (hy : left y = σ s) :
    ∃ (B : CommRingCat) (v : Spec B ⟶ S) (t : Spec B),
      Etale v ∧ v t = s ∧
      ∃ (Z : Scheme) (l : Z ⟶ pullback f v) (τ : Spec B ⟶ Z) (u w : B)
        (n : Z ⟶ Spec (CommRingCat.of (OriginalRing u w))),
        Etale l ∧ Etale n ∧
        l ≫ pullback.snd f v = n ≫ relativeAffineNodeProjection (u * w) ∧
        τ ≫ n = Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom) ∧
        (τ ≫ l) ≫ pullback.fst f v = v ≫ σ := by
  obtain ⟨B, v, c, t, hv, _, _, ht, Z, l, r, τ, hl, hr, hL, hτL, hMark, _⟩ :=
    actualRelativeMarkedEtaleChart_exists f σ hσ j (relativeAffineNodeProjection h) left right hGround s y hy
  let ρ := (Spec.preimage c).hom
  have hc : Spec.map (CommRingCat.ofHom ρ) = c := Spec.map_preimage c
  let p := relativeAffineNodeProjection h
  let p' := relativeAffineNodeProjection (ρ h)
  have hPb : IsPullback (Spec.map (CommRingCat.ofHom (NodeTensor.coefficientChange ρ h))) p' p c := by
    rw [← hc]
    exact NodeTensor.coefficientChange_isPullback ρ h
  let e := hPb.isoPullback
  let n₀ := r ≫ e.inv
  let : Etale r := hr
  let : Etale n₀ := inferInstanceAs (Etale (r ≫ e.inv))
  have hNP : n₀ ≫ p' = r ≫ pullback.snd p c := by
    change (r ≫ e.inv) ≫ p' = _
    rw [Category.assoc, hPb.isoPullback_inv_snd]
  have hτ : τ ≫ n₀ ≫ p' = 𝟙 (Spec B) := by
    rw [hNP, ← hL, ← Category.assoc]
    exact hτL
  let u := relativeNodalMarkX (ρ h) n₀ τ
  let w := relativeNodalMarkY (ρ h) n₀ τ
  let n := normalizedRelativeNodalChart (ρ h) n₀ τ hτ
  refine ⟨B, v, t, hv, ht, Z, l, τ, u, w, n, hl,
    normalizedRelativeNodalChart_etale _ _ _ _, ?_, normalizedRelativeNodalChart_section _ _ _ _, hMark⟩
  rw [show n ≫ relativeAffineNodeProjection (u * w) = n₀ ≫ p' from
    normalizedRelativeNodalChart_over (ρ h) n₀ τ hτ, hNP]
  exact hL

end WP.AlgebraicGeometry
