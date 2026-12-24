import Papers.WP.Proof.AlgebraicGeometry.ActualLocalPointCoordinates
import Papers.WP.Proof.Geometry.Node.LaurentMatchingConstants
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSchemeThreePointRigidity

/-! Three-point rigidity on the projective line for natural infinitesimal
displacements. No projectivity hypothesis on a representing scheme is needed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TrivSqZeroExt Polynomial
open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveLineSpecialPoints
open scoped DualNumber WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.ActualLocalPointDisplacement

variable {K : Type} [Field K] (d : ActualLocalPointDisplacement (lineStructureMorphism K))

private abbrev L (K : Type) [Field K] := LaurentPolynomial K
private abbrev f (K : Type) [Field K] := algebraMap (L K) (FractionRing (L K))
private abbrev u (K : Type) [Field K] := lineLaurentPolynomial K
private abbrev r (K : Type) [Field K] (b : Bool) := (f K).comp (u K b)
private abbrev g (b : Bool) := d.coordinate (linePolynomialChart K b) (r K b)

private theorem inv_eq (K : Type) [Field K] : u K false X * u K true X = 1 := by
  change Polynomial.aeval (LaurentPolynomial.T (-1) : L K) X *
    Polynomial.aeval (LaurentPolynomial.T 1 : L K) X = 1
  rw [Polynomial.aeval_X, Polynomial.aeval_X, ← LaurentPolynomial.T_add]
  exact LaurentPolynomial.T_zero

private theorem arrow_comp {A C D : Type} [CommRing A] [CommRing C] [CommRing D]
    (u : A →+* C) (v : C →+* D) :
    actualSocleArrow (v.comp u) = actualSocleArrow v ≫ actualSocleArrow u :=
  Spec.map_comp _ _

private theorem overlap : g d false X * g d true X = 1 := by
  let H := lineLaurent_isPullback K
  have hw : actualSocleArrow (g d true) ≫ linePolynomialChart K true =
      actualSocleArrow (g d false) ≫ linePolynomialChart K false := by
    rw [g, g, d.coordinate_spec, d.coordinate_spec, r, r, arrow_comp, arrow_comp,
      Category.assoc, Category.assoc]
    exact congrArg d.lift (congrArg (actualSocleArrow (f K) ≫ ·) (lineLaurent_square K).symm)
  let q := H.lift _ _ hw
  let t := (Spec.preimage q).hom
  have ht : actualSocleArrow t = q := Spec.map_preimage q
  have eq (b : Bool) : t.comp (u K b) = g d b := by
    have h : actualSocleArrow (t.comp (u K b)) = actualSocleArrow (g d b) := by
      rw [arrow_comp, ht]
      cases b
      · exact H.lift_snd _ _ _
      · exact H.lift_fst _ _ _
    exact RingHom.ext fun z => ConcreteCategory.congr_hom (Spec.map_injective h) z
  rw [← eq false, ← eq true, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, inv_eq, map_one]

private theorem matching (p q : K[X]) (hp : (g d false X).snd = r K false (X * p))
    (hq : (g d true X).snd = r K true (X * q)) :
    LaurentPolynomial.invert p.toLaurent = (-q).toLaurent := by
  have he := congrArg TrivSqZeroExt.snd (overlap d)
  rw [DualNumber.snd_mul, hp, hq, show (g d false X).fst = r K false X from
    d.coordinate_fst _ _ _, show (g d true X).fst = r K true X from d.coordinate_fst _ _ _,
    map_mul, map_mul, snd_one] at he
  have hm : r K false X * r K true X = 1 := by
    rw [r, r, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, inv_eq, map_one]
  have ht : r K false p = r K true (-q) := by
    rw [← mul_assoc, mul_right_comm (r K false X) (r K false p), hm, one_mul, one_mul] at he
    rw [map_neg, eq_neg_iff_add_eq_zero, add_comm]
    exact he
  have hu : u K false p = u K true (-q) := IsFractionRing.injective (L K) _ ht
  unfold u at hu
  rw [lineLaurent_negative, lineLaurent_positive] at hu
  change LaurentPolynomial.invert (algebraMap K[X] (LaurentPolynomial K) p) =
    algebraMap K[X] (LaurentPolynomial K) (-q) at hu
  simpa only [LaurentPolynomial.algebraMap_eq_toLaurent] using hu

variable (t : K) (ht : t ≠ 0)
    (h₀ : d.lift (affinePoint K 0) = Spec.algebraMap K K[ε] ≫ affinePoint K 0)
    (h₁ : d.lift (affinePoint K t) = Spec.algebraMap K K[ε] ≫ affinePoint K t)
    (h₂ : d.lift (infinityPoint K) = Spec.algebraMap K K[ε] ≫ infinityPoint K)

include ht h₀ h₁ h₂ in
/-- If the two ends and a third distinct point are fixed, every local
reduced point in the primary coordinate chart is fixed. -/
theorem primary_rigid {C : Type} [CommRing C] [_root_.IsReduced C] [IsLocalRing C]
    (a : K[X] →+* C) :
    d.lift (actualSocleArrow a ≫ linePolynomialChart K false) =
      Spec.algebraMap C C[ε] ≫ actualSocleArrow a ≫ linePolynomialChart K false := by
  obtain ⟨p, hp⟩ := d.coordinate_regular (linePolynomialChart K false) X
  obtain ⟨q, hq⟩ := d.coordinate_regular (linePolynomialChart K true) X
  have h0 : aeval (0 : K) p = 0 := (hp (aeval (0 : K) : K[X] →ₐ[K] K).toRingHom).symm.trans
    ((d.line_constant_iff false (aeval (0 : K) : K[X] →ₐ[K] K).toRingHom).mp h₀)
  have h1 : aeval t p = 0 := (hp (aeval t : K[X] →ₐ[K] K).toRingHom).symm.trans
    ((d.line_constant_iff false (aeval t : K[X] →ₐ[K] K).toRingHom).mp h₁)
  have h2 : aeval (0 : K) q = 0 := (hq (aeval (0 : K) : K[X] →ₐ[K] K).toRingHom).symm.trans
    ((d.line_constant_iff true (aeval (0 : K) : K[X] →ₐ[K] K).toRingHom).mp h₂)
  obtain ⟨p', ep⟩ :=
    X_dvd_iff (f := p) |>.mpr (by rw [coeff_zero_eq_aeval_zero]; exact h0)
  obtain ⟨q', eq⟩ :=
    X_dvd_iff (f := q) |>.mpr (by rw [coeff_zero_eq_aeval_zero]; exact h2)
  obtain ⟨b, ⟨hb, _⟩, _⟩ := LaurentMatching.existsUnique_constants p' (-q')
    (matching d p' q' (ep ▸ hp (r K false)) (eq ▸ hq (r K true)))
  rw [ep, hb, map_mul, aeval_X, aeval_C] at h1
  have hz : b = 0 := (mul_eq_zero.mp h1).resolve_left ht
  rw [d.line_constant_iff, hp, ep, hb, hz, map_zero, mul_zero, map_zero]

include ht h₀ h₁ h₂ in
/-- There is no nonempty open of moving points on a three-pointed
projective line, even when tested by arbitrary local reduced rings. -/
theorem exists_fixed_in_open (V : Set (projectiveLine K)) (ho : IsOpen V) (hv : V.Nonempty) :
    ∃ (C : Type) (_ : CommRing C) (_ : _root_.IsReduced C) (_ : IsLocalRing C)
      (w : Spec (CommRingCat.of C) ⟶ projectiveLine K),
      w (IsLocalRing.closedPoint C) ∈ V ∧ d.lift w = Spec.algebraMap C C[ε] ≫ w := by
  let i := linePolynomialChart K false
  let Y := Spec (CommRingCat.of K[X])
  have hd : DenseRange i := (ProjectiveLineRigidity.primary_dominant K).1
  obtain ⟨P, hP⟩ := hd.exists_mem_open ho hv
  let k := Y.fromSpecResidueField P
  let a := (Spec.preimage k).hom
  have ha : actualSocleArrow a = k := Spec.map_preimage k
  refine ⟨Y.residueField P, inferInstance, inferInstance, inferInstance, actualSocleArrow a ≫ i,
    ?_, primary_rigid d t ht h₀ h₁ h₂ a⟩
  rw [ha, Scheme.Hom.comp_apply]
  exact (congrArg i (Y.fromSpecResidueField_apply P
    (IsLocalRing.closedPoint (Y.residueField P)))).symm ▸ hP

end WP.AlgebraicGeometry.MarkedCurves.ActualLocalPointDisplacement
