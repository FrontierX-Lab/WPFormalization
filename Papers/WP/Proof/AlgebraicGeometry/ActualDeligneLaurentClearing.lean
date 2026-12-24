import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLaurentFunctional

/-! Each section of the Laurent overlap extends into both polynomial charts
after multiplication by all sufficiently large powers of their own coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace LaurentPolynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K) (M : X.Modules)

private abbrev P := Polynomial K
private abbrev L := LaurentPolynomial K
private abbrev U (i : Bool) := f ⁻¹ᵁ (linePolynomialChart K i).opensRange
private abbrev V := f ⁻¹ᵁ (lineOverlap K).opensRange
private abbrev C (i : Bool) := Γ(M, U f i)
private abbrev D := Γ(M, V f)
private abbrev hV (i : Bool) : V f ≤ U f i := f.preimage_mono (by
  rw [lineOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right)
private abbrev chartP (i : Bool) : Module (P (K := K)) (C f M i) :=
  Module.compHom _ (actualLineChartCoefficient f i)
private abbrev chartK (i : Bool) : Module K (C f M i) :=
  Module.compHom _ ((actualLineChartCoefficient f i).comp Polynomial.C)
private abbrev overlapL : Module (L (K := K)) (D f M) :=
  Module.compHom _ (actualLineOverlapCoefficient f)
private abbrev overlapK : Module K (D f M) :=
  Module.compHom _ ((actualLineOverlapCoefficient f).comp LaurentPolynomial.C)
private abbrev res (i : Bool) := openModuleRestriction M (hV f i)

local instance fixedFalseGroundModule : Module K (C f M false) := chartK f M false
local instance fixedTrueGroundModule : Module K (C f M true) := chartK f M true

private abbrev δ := actualFiniteProjectiveLine_framedModuleGroundDifference f M


private theorem X_image (i : Bool) :
    openCoefficientRestriction (hV f i) (actualLineChartCoefficient f i Polynomial.X) =
      actualLineOverlapCoefficient f (T (if i then 1 else -1)) := by
  let j := linePolynomialChart K i
  let l := lineOverlap K
  let c := affineImageSectionsIso j
  let d := affineImageSectionsIso l
  have h : l.opensRange ≤ j.opensRange := by
    dsimp only [j, l]
    rw [lineOverlap_range]
    cases i
    · exact inf_le_left
    · exact inf_le_right
  have hn := ConcreteCategory.congr_hom (lineOverlap_sections K i h) (c.inv Polynomial.X)
  let r := (projectiveLine K).presheaf.map (homOfLE h).op
  have he : lineLaurentPolynomial K i Polynomial.X = (T (if i then 1 else -1) :
      LaurentPolynomial K) := by
    cases i
    · rw [lineLaurent_negative, RingHom.comp_apply, lineLaurent_positive]
      simp
    · rw [lineLaurent_positive]
      simp
  change d.hom (r (c.inv Polynomial.X)) =
    lineLaurentPolynomial K i (c.hom (c.inv Polynomial.X)) at hn
  rw [Iso.inv_hom_id_apply, he] at hn
  have hr : r (c.inv Polynomial.X) = d.inv (T (if i then 1 else -1)) := by
    apply (ConcreteCategory.bijective_of_isIso d.hom).injective
    rw [hn, Iso.inv_hom_id_apply]
  change openCoefficientRestriction (hV f i) (f.app _ (c.inv Polynomial.X)) =
    f.app l.opensRange (d.inv (T (if i then 1 else -1)))
  rw [← hr]
  exact (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) (c.inv Polynomial.X)).symm

set_option maxHeartbeats 950000 in
-- Localize on the pulled back affine chart at its original coordinate.
theorem clears [IsFinite f] [M.IsQuasicoherent] (i : Bool) (z : D f M) :
    letI := overlapL f M
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
      (T (if i then (m : ℤ) else -(m : ℤ)) : LaurentPolynomial K) • z ∈
        Set.range (res f M i) := by
  let := overlapL f M
  let c := actualLineChartCoefficient f i (Polynomial.X : Polynomial K)
  have hc : X.basicOpen c = V f := by
    change X.basicOpen (f.app _ (linePositivePowerChartCoordinate K i)) = _
    rw [← Scheme.preimage_basicOpen]
    rw [show (projectiveLine K).basicOpen (linePositivePowerChartCoordinate K i) =
      (lineOverlap K).opensRange by
        simpa using linePositivePowerChartCoordinate_basicOpen K i Nat.zero_lt_one]
  have hU : IsAffineOpen (U f i) :=
    (isAffineOpen_opensRange (linePolynomialChart K i)).preimage f
  have H (W : X.Opens) (u : W = X.basicOpen c) (h : W ≤ U f i) :
      letI := Module.compHom Γ(M, W) (openCoefficientRestriction h)
      IsLocalizedModule.Away c (actualAffineModuleRestriction M W h) := by
    subst W
    exact actualAffineOpenModule_basicOpenLocalization hU M c
  let g := openCoefficientRestriction (hV f i)
  let : Module Γ(X, U f i) (D f M) := Module.compHom _ g
  let := H _ hc.symm (hV f i)
  obtain ⟨n,x,hx⟩ := IsLocalizedModule.Away.surj
    (actualAffineModuleRestriction M (V f) (hV f i)) c z
  change g (c ^ n) • z = res f M i x at hx
  refine ⟨n, fun m hm => ⟨c ^ (m-n) • x, ?_⟩⟩
  rw [map_smulₛₗ]
  change g (c ^ (m-n)) • res f M i x =
    actualLineOverlapCoefficient f (T (if i then (m : ℤ) else -(m : ℤ))) • z
  rw [← hx, ← mul_smul, ← map_mul, ← pow_add, Nat.sub_add_cancel hm, map_pow,
    show g c = _ from X_image f i, ← map_pow, T_pow]
  cases i <;> simp

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
