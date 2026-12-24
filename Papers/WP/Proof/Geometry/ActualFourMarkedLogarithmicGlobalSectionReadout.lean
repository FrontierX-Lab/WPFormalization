import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicNativeProbeFrame
import Papers.WP.Proof.Geometry.ActualAbsoluteProjectivePlaneProbeSection
import Papers.WP.Proof.Geometry.ActualFourMarkedGlobalLogarithmicLine
import Batteries.Tactic.OpenPrivate

/-! The genuine two global sections of the original positive line
give the actual two Cartier equations on their original affine test probes. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.OriginalMarkedCartier WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.Geometry.GlobalConormal

open private nativeResidueGround
  from Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicNativeChartReadout

variable (K : Type) [Field K] {D : Type} [CommRing D]
  (i j k : Fin 3) (θ : nativeRing K j →+* D)
  (hk : IsUnit (θ (nativeLogarithmicResidueValues K i j k)))

private abbrev P := actualFourMarkedLogarithmicPlaneMap K
private abbrev q := Spec.map (CommRingCat.ofHom θ) ≫ originalLogCutChart K i j

private abbrev denominator := absoluteLogarithmicPlaneCoordinate K k

/-- The actual global sections are their original native Cartier
coefficients up to the same explicit denominator unit on each native probe. -/
theorem actualFourMarkedGlobalLogarithmicSection_nativeProbe (b : Bool) :
    let X := Spec (CommRingCat.of D)
    let r := (hk.unit⁻¹).val * θ (originalLogCutCoefficient K i j b)
    sectionImage (q K i j θ) (actualFourMarkedGlobalLogarithmicSection K b) =
      Scalars.multiply X ((Scheme.ΓSpecIso (CommRingCat.of D)).inv r) ≫
        (actualFourMarkedLogarithmicNativeProbeFrame K i j k θ hk).hom := by
  intro X r
  let f := q K i j θ
  let p := P K
  let S := absoluteLogarithmicPlaneComplementarySection K b
  let C := absoluteLogarithmicPlaneCoordinate K k
  let E := (Scheme.Modules.pullbackComp f p).app (absoluteLogarithmicPlanePositive K)
  change sectionImage f (sectionImage p S) =
    Scalars.multiply X ((Scheme.ΓSpecIso (CommRingCat.of D)).inv r) ≫
      sectionImage (f ≫ p) C ≫ E.inv
  rw [← sectionImage_comp_inv f p S, ← Category.assoc]
  apply (cancel_mono E.inv).mpr
  unfold f p q P
  rw [Category.assoc, actualFourMarkedLogarithmicNativeChart_probe K i j θ k hk]
  have h := absoluteLogarithmicPlaneComplementarySection_probe_frame
    K (nativeResidueGround K θ) (fun l => θ (nativeLogarithmicResidueValues K i j l)) k hk b
  dsimp only [r]
  rw [nativeLogarithmicResidueValues_cut K i j b]
  cases b <;> simpa only [X, S, C, ↓reduceIte, Bool.false_eq_true, map_sub, map_neg] using h

/-- The actual evaluated section, in its genuine original unit frame,
has the very same principal ideal as the true original Cartier coefficient. -/
theorem actualFourMarkedGlobalLogarithmicSection_nativeProbe_span (b : Bool) :
    let X := Spec (CommRingCat.of D)
    let E := actualFourMarkedLogarithmicNativeProbeFrame K i j k θ hk
    let c := (sectionImage (q K i j θ) (actualFourMarkedGlobalLogarithmicSection K b) ≫
      E.inv).app ⊤ (1 : Γ(X, ⊤))
    Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of D)).hom c} =
      Ideal.span {θ (originalLogCutCoefficient K i j b)} := by
  intro X E c
  let e := Scheme.ΓSpecIso (CommRingCat.of D)
  let s := sectionImage (q K i j θ) (actualFourMarkedGlobalLogarithmicSection K b)
  let a := θ (originalLogCutCoefficient K i j b)
  let r := (hk.unit⁻¹).val * a
  have h := actualFourMarkedGlobalLogarithmicSection_nativeProbe K i j k θ hk b
  have h₀ := congrArg (fun d => d ≫ E.inv) h
  change s ≫ E.inv = (Scalars.multiply X (e.inv r) ≫ E.hom) ≫ E.inv at h₀
  rw [Category.assoc (Scalars.multiply X (e.inv r)), Iso.hom_inv_id, Category.comp_id] at h₀
  change Ideal.span {e.hom ((s ≫ E.inv).app ⊤ (1 : Γ(X, ⊤)))} = Ideal.span {a}
  have hScalar : (Scalars.multiply X (e.inv r)).app ⊤ (1 : Γ(X, ⊤)) = e.inv r := by
    rw [Scalars.multiply_value, one_mul]
    change X.presheaf.map (𝟙 (Opposite.op ⊤)) (e.inv r) = e.inv r
    rw [X.presheaf.map_id, CommRingCat.id_apply]
  have hValue : e.hom (e.inv r) = r := e.inv_hom_id_apply r
  rw [h₀, hScalar, hValue]
  exact Ideal.span_singleton_mul_left_unit (hk.unit⁻¹).isUnit a

end WP.Geometry.GlobalConormal
