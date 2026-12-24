import Papers.WP.Proof.Geometry.ActualAbsoluteProjectivePlaneCutReadout
import Papers.WP.Proof.Geometry.ActualProjectiveMixedRatioProbe
import Papers.WP.Proof.Geometry.ActualAbsoluteProjectivePlaneProbeFrame
import Papers.WP.Proof.Geometry.ActualOverFramePulledSectionRatio
import Batteries.Tactic.OpenPrivate

/-! The true positive-line sections on the absolute plane evaluate
to the original homogeneous ratios on each true affine probe. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
open WP.AlgebraicGeometry WP.Geometry.ProjectiveConicO1 WP.Geometry.OriginalMarkedCartier
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.Geometry.GlobalConormal

open private probe_factor from Papers.WP.Proof.Geometry.ActualAbsoluteProjectivePlaneProbeFrame

variable (K : Type) [CommRing K] {D : Type} [CommRing D]

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev grade := MvPolynomial.homogeneousSubmodule (Fin 3) K
private abbrev coord := MvPolynomial.X (R := K) (σ := Fin 3)
private abbrev degree := MvPolynomial.isHomogeneous_X K (σ := Fin 3)
private abbrev U := coordinateOpen (grade K) (coord K)
private abbrev hc := positiveUnit_cocycle (grade K) (coord K) (degree K)

variable (φ : K →+* D) (x : Fin 3 → D) (i : Fin 3) (hi : IsUnit (x i))

private abbrev γ := CommRingCat.ofHom (projectiveCoordinateRingHom φ x i hi)
private abbrev q := projectiveCoordinateProbe φ x i hi
private abbrev g := Spec.map (γ K (D := D) φ x i hi) ≫
  (Proj.basicOpenIsoSpec (grade K) (coord K i) (degree K i) Nat.zero_lt_one).inv

private abbrev e := Scheme.ΓSpecIso (CommRingCat.of D)

private theorem probe_ratioOn_mul (j : Fin 3) :
    x i * (e (D := D)).hom
      ((q K (D := D) φ x i hi).appLE (U K i) ⊤
        (absoluteLogarithmicPlaneProbe_preimage K φ x i hi)
        (ratioOn (grade K) (coord K) (degree K) (U K i) i j le_rfl)) = x j := by
  let ψ := MvPolynomial.eval₂Hom φ x
  have hψ : IsUnit (ψ (coord K i)) := by
    change IsUnit (MvPolynomial.eval₂Hom φ x (MvPolynomial.X i))
    rw [MvPolynomial.eval₂Hom_X']
    exact hi
  have h : ψ (coord K i) * (e (D := D)).hom
      ((q K (D := D) φ x i hi).appLE (U K i) ⊤
        (absoluteLogarithmicPlaneProbe_preimage K φ x i hi)
        (ratioOn (grade K) (coord K) (degree K) (U K i) i j le_rfl)) = ψ (coord K j) :=
    homogeneousCoordinateProbe_mixedRatio_mul (grade K) ψ (coord K i) (coord K j)
      (degree K i) (degree K j) hψ
  simpa only [ψ, coord, MvPolynomial.eval₂Hom_X'] using h

/-- In the original chart frame, multiplying the actual evaluated
complementary section by the denominator recovers exactly its original linear form. -/
theorem absoluteLogarithmicPlaneProbe_complementary_coefficient
    (b : Bool) :
    let S := absoluteLogarithmicPlaneComplementarySection K b
    let W := U K i
    let c := ThreeChartLineSheaf.localFrame _ _ _ (hc K) i W le_rfl
      (WP.Geometry.ModuleHomSheaf.unitSectionEquiv
        (absoluteLogarithmicPlane K) (absoluteLogarithmicPlanePositive K) W (S.over W))
    x i * (e (D := D)).hom
      ((q K (D := D) φ x i hi).appLE W ⊤
        (absoluteLogarithmicPlaneProbe_preimage K φ x i hi) c) =
      if b then x 0 - x 2 else -x 1 := by
  intro S W c
  have hc := absoluteLogarithmicPlaneComplementarySection_coefficient K b i W le_rfl
  change c = _ at hc
  rw [hc]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, map_neg, mul_neg]
    rw [probe_ratioOn_mul K φ x i hi 1]
  · simp only [↓reduceIte, map_sub, mul_sub]
    rw [probe_ratioOn_mul K φ x i hi 0, probe_ratioOn_mul K φ x i hi 2]

/-- As an entire module arrow on the actual affine probe, the true
section is the original linear coefficient divided by the chosen unit. -/
theorem absoluteLogarithmicPlaneComplementarySection_probe_frame (b : Bool) :
    let X := Spec (CommRingCat.of D)
    let r := (hi.unit⁻¹).val * (if b then x 0 - x 2 else -x 1)
    sectionImage (q K (D := D) φ x i hi) (absoluteLogarithmicPlaneComplementarySection K b) =
      Scalars.multiply X ((e (D := D)).inv r) ≫
        sectionImage (q K (D := D) φ x i hi) (absoluteLogarithmicPlaneCoordinate K i) := by
  intro X r
  let Y := absoluteLogarithmicPlane K
  let L := absoluteLogarithmicPlanePositive K
  let W := U K i
  let E := ThreeChartLineSheaf.localSheafIso Y (U K)
    (positiveUnit (grade K) (coord K) (degree K)) (hc K) i
  let S : unit Y ⟶ L := absoluteLogarithmicPlaneComplementarySection K b
  let T : unit Y ⟶ L := absoluteLogarithmicPlaneCoordinate K i
  let c : Γ(Y, W) := overMapValue Y L (unit Y) W E.hom le_rfl
    (Scheme.Modules.Hom.app S W (1 : Γ(Y, W)))
  have hT := actualHomogeneousCoordinateArrow_overFrame (grade K) (coord K) (degree K) i
  have ht := congrArg (fun z : (unit Y).over W ⟶ (unit Y).over W =>
    z.val.app (op (Over.mk (𝟙 W))) (1 : Γ(Y, W))) hT
  change overMapValue Y L (unit Y) W E.hom le_rfl
    (Scheme.Modules.Hom.app T W (1 : Γ(Y, W))) = (1 : Γ(Y, W)) at ht
  let u := q K (D := D) φ x i hi
  let f := g K φ x i hi ≫ W.ι
  have hq : f = u := probe_factor K φ x i hi
  have ha := actualOverFramePulledSection_ratio W (g K φ x i hi) E S T c (by rw [ht, mul_one])
  let hU := absoluteLogarithmicPlaneProbe_preimage K φ x i hi
  have hr : u.appLE W ⊤ hU c = (e (D := D)).inv r := by
    apply (ConcreteCategory.bijective_of_isIso (e (D := D)).hom).injective
    rw [Iso.inv_hom_id_apply]
    have h := absoluteLogarithmicPlaneProbe_complementary_coefficient K φ x i hi b
    change x i * (e (D := D)).hom (u.appLE W ⊤ hU c) = _ at h
    rw [← hi.unit_spec] at h
    have hh := congrArg (fun t : D => (hi.unit⁻¹).val * t) h
    rw [← mul_assoc, hi.unit.inv_mul, one_mul] at hh
    exact hh
  have hf : ⊤ ≤ f ⁻¹ᵁ W := fun z _ => (g K φ x i hi z).property
  change sectionImage f S = Scalars.multiply X (f.appLE W ⊤ hf c) ≫ sectionImage f T at ha
  have hApp := scheme_appLE_congr f u hq W ⊤ hf hU
  rw [hApp, hr] at ha
  let B := (Scheme.Modules.pullbackCongr hq).hom.app L
  let a := Scalars.multiply X ((e (D := D)).inv r)
  have h := congrArg (fun d : unit X ⟶ (Scheme.Modules.pullback f).obj L => d ≫ B) ha
  change sectionImage f S ≫ B = (a ≫ sectionImage f T) ≫ B at h
  change sectionImage u S = a ≫ sectionImage u T
  calc
    _ = sectionImage f S ≫ B := (sectionImage_congr hq S).symm
    _ = (a ≫ sectionImage f T) ≫ B := h
    _ = a ≫ (sectionImage f T ≫ B) := Category.assoc _ _ _
    _ = _ := congrArg (fun d => a ≫ d) (sectionImage_congr hq T)

end WP.Geometry.GlobalConormal
