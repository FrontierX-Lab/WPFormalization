import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointOriginalShortProjectiveMorphism
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! The normalized short coordinates define a map of the original curve to the actual Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open WP.Geometry.GroundSections
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

private def coefficients (O : X.Opens) : K →+* Γ(X, O) :=
  (constants q ≫ actualPoleRestrict (show O ≤ (⊤ : X.Opens) from le_top)).hom

private theorem coefficients_restrict {U W : X.Opens} (h : W ≤ U) (c : K) :
    actualPoleRestrict h (coefficients q U c) = coefficients q W c :=
  actualPoleRestrict_comp h le_top (constants q c)

private theorem actualOpenCoefficientChart_over (O : X.Opens) :
    fromOriginalOpenSections O (coefficients q O) = O.ι ≫ q := by
  have hi : actualPoleRestrict (show O ≤ (⊤ : X.Opens) from le_top) ≫ O.topIso.inv =
      O.ι.appTop := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv, ← Functor.map_comp]
    rfl
  have h : CommRingCat.ofHom (coefficients q O) ≫ O.topIso.inv = constants (O.ι ≫ q) := by
    change (constants q ≫ actualPoleRestrict le_top) ≫ O.topIso.inv = constants (O.ι ≫ q)
    rw [Category.assoc, hi]
    exact constants_naturality O.ι q
  rw [fromOriginalOpenSections, h, constants, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

set_option maxHeartbeats 1450000 in
-- The two literal chart presentations are compared on their actual intersection.
/-- The literal equations on the two original opens and their reciprocal
identity produce the actual morphism to the short cubic over the ground ring. -/
theorem exists_actualGenusOneOriginalShortProjectiveMap
    (A B : K) (P V : X.Opens) (hCover : P ⊔ V = ⊤) (u v : Γ(X, P)) (x y : Γ(X, V))
    (hY : v = u ^ 3 + coefficients q P A * u * v ^ 2 + coefficients q P B * v ^ 3)
    (hZ : y ^ 2 = x ^ 3 + coefficients q V A * x + coefficients q V B)
    (hU : actualPoleRestrict (show P ⊓ V ≤ P from inf_le_left) u *
      actualPoleRestrict (show P ⊓ V ≤ V from inf_le_right) y =
        actualPoleRestrict (show P ⊓ V ≤ V from inf_le_right) x)
    (hV : actualPoleRestrict (show P ⊓ V ≤ P from inf_le_left) v *
      actualPoleRestrict (show P ⊓ V ≤ V from inf_le_right) y = 1) :
    ∃ (F : X ⟶ projectiveCurve K A B)
      (fY : chartRing K A B 1 →+* Γ(X, P)) (fZ : chartRing K A B 2 →+* Γ(X, V)),
      F ≫ toBase K A B = q ∧
      P.ι ≫ F = fromOriginalOpenSections P fY ≫ intoCurve K A B 1 ∧
      V.ι ≫ F = fromOriginalOpenSections V fZ ≫ intoCurve K A B 2 ∧
      (∀ r, fY (chartGround K A B 1 r) = coefficients q P r) ∧
      (∀ r, fZ (chartGround K A B 2 r) = coefficients q V r) ∧
      (∀ i, fY (chartCoordinate K A B 1 i) = (![u, 1, v] : Fin 3 → Γ(X, P)) i) ∧
      ∀ i, fZ (chartCoordinate K A B 2 i) = (![x, y, 1] : Fin 3 → Γ(X, V)) i := by
  let W := P ⊓ V
  let rY := actualPoleRestrict (show W ≤ P from inf_le_left)
  let rZ := actualPoleRestrict (show W ≤ V from inf_le_right)
  let Y : Fin 3 → Γ(X, P) := ![u, 1, v]
  let Z : Fin 3 → Γ(X, V) := ![x, y, 1]
  have hEvalY : eval₂Hom (coefficients q P) Y (equation K A B) = 0 := by
    simp only [equation, map_sub, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X']
    change (1 : Γ(X, P)) ^ 2 * v - u ^ 3 - coefficients q P A * u * v ^ 2 -
      coefficients q P B * v ^ 3 = 0
    linear_combination hY
  have hEvalZ : eval₂Hom (coefficients q V) Z (equation K A B) = 0 := by
    simp only [equation, map_sub, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X']
    change y ^ 2 * 1 - x ^ 3 - coefficients q V A * x * 1 ^ 2 -
      coefficients q V B * 1 ^ 3 = 0
    linear_combination hZ
  let fY := chartDehomogenize K A B 1 (coefficients q P) Y rfl hEvalY
  let fZ := chartDehomogenize K A B 2 (coefficients q V) Z rfl hEvalZ
  have hGroundY (k : K) : fY (chartGround K A B 1 k) = coefficients q P k :=
    chartDehomogenize_ground K A B 1 (coefficients q P) Y rfl hEvalY k
  have hGroundZ (k : K) : fZ (chartGround K A B 2 k) = coefficients q V k :=
    chartDehomogenize_ground K A B 2 (coefficients q V) Z rfl hEvalZ k
  have hCoordinatesY (i : Fin 3) : fY (chartCoordinate K A B 1 i) = Y i :=
    chartDehomogenize_coordinate K A B 1 (coefficients q P) Y rfl hEvalY i
  have hCoordinatesZ (i : Fin 3) : fZ (chartCoordinate K A B 2 i) = Z i :=
    chartDehomogenize_coordinate K A B 2 (coefficients q V) Z rfl hEvalZ i
  let YW : Fin 3 → Γ(X, W) := ![rY u, 1, rY v]
  let ZW : Fin 3 → Γ(X, W) := ![rZ x, rZ y, 1]
  have hCoeffY (k : K) : rY (coefficients q P k) = coefficients q W k :=
    coefficients_restrict q inf_le_left k
  have hCoeffZ (k : K) : rZ (coefficients q V k) = coefficients q W k :=
    coefficients_restrict q inf_le_right k
  have hEvalYW : eval₂Hom (coefficients q W) YW (equation K A B) = 0 := by
    have he := congrArg rY hY
    simp only [map_add, map_mul, map_pow] at he
    rw [hCoeffY A, hCoeffY B] at he
    simp only [equation, map_sub, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X']
    change (1 : Γ(X, W)) ^ 2 * rY v - rY u ^ 3 -
      coefficients q W A * rY u * rY v ^ 2 - coefficients q W B * rY v ^ 3 = 0
    linear_combination he
  have hEvalZW : eval₂Hom (coefficients q W) ZW (equation K A B) = 0 := by
    have he := congrArg rZ hZ
    simp only [map_add, map_mul, map_pow] at he
    rw [hCoeffZ A, hCoeffZ B] at he
    simp only [equation, map_sub, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X']
    change rZ y ^ 2 * 1 - rZ x ^ 3 - coefficients q W A * rZ x * 1 ^ 2 -
      coefficients q W B * 1 ^ 3 = 0
    linear_combination he
  obtain ⟨θ,hθY,hθZ⟩ := exists_markAffineOverlapEvaluation K A B (coefficients q W)
    (rZ x) (rZ y) (rY u) (rY v) hU hV hEvalZW hEvalYW
  have hRestrictY :
      rY.hom.comp fY = chartDehomogenize K A B 1 (coefficients q W) YW rfl hEvalYW := by
    apply chartDehomogenize_eq_of_readouts
    · intro k
      rw [RingHom.comp_apply, hGroundY]
      exact coefficients_restrict q inf_le_left k
    · intro i
      rw [RingHom.comp_apply, hCoordinatesY]
      fin_cases i <;> simp [Y,YW]
  have hRestrictZ :
      rZ.hom.comp fZ = chartDehomogenize K A B 2 (coefficients q W) ZW rfl hEvalZW := by
    apply chartDehomogenize_eq_of_readouts
    · intro k
      rw [RingHom.comp_apply, hGroundZ]
      exact coefficients_restrict q inf_le_right k
    · intro i
      rw [RingHom.comp_apply, hCoordinatesZ]
      fin_cases i <;> simp [Z,ZW]
  obtain ⟨F,hF_Y,hF_Z⟩ := exists_actualOriginalShortProjectiveMorphism K A B P V hCover fY fZ θ
    (hθY.trans hRestrictY.symm) (hθZ.trans hRestrictZ.symm)
  have hBase (b : Bool) :
      (if b then V else P).ι ≫ F ≫ toBase K A B = (if b then V else P).ι ≫ q := by
    cases b
    · change P.ι ≫ F ≫ toBase K A B = P.ι ≫ q
      have hg : fY.comp (chartGround K A B 1) = coefficients q P := RingHom.ext hGroundY
      rw [← Category.assoc, hF_Y, Category.assoc, intoCurve_toBase,
        ← fromOriginalOpenSections_comp, hg, actualOpenCoefficientChart_over]
    · change V.ι ≫ F ≫ toBase K A B = V.ι ≫ q
      have hg : fZ.comp (chartGround K A B 2) = coefficients q V := RingHom.ext hGroundZ
      rw [← Category.assoc, hF_Z, Category.assoc, intoCurve_toBase,
        ← fromOriginalOpenSections_comp, hg, actualOpenCoefficientChart_over]
  let O : Bool → X.Opens := fun j => if j then V else P
  have hO : IsOpenCover O := IsOpenCover.mk (by simpa [iSup_bool_eq, O, sup_comm] using hCover)
  let C := X.openCoverOfIsOpenCover O hO
  exact ⟨F, fY, fZ, C.hom_ext _ _ hBase, hF_Y, hF_Z, hGroundY, hGroundZ,
    hCoordinatesY, hCoordinatesZ⟩

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
