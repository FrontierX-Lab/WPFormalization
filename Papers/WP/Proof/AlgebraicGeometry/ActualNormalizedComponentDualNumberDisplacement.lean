import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalDualNumberDivisorDisplacement
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentCanonicalFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentSpecialDivisor

/-! The infinitesimal displacement on an original normalized component
vanishes on its actual normalized marked and branch points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TrivSqZeroExt
open Scheme.IdealSheafData
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
  {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e i))
private abbrev v := Sigma.ι (N e) j ≫ actualReducedCurveComponentNormalizationMap e
private abbrev r := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j) ≫ q
private abbrev base := Spec.algebraMap K K[ε]
private abbrev Q := pullback (r q e j) (base (K := K))

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsReduced X]
  [AlgebraicGeometry.IsNoetherian X] [IsProper q] in
private theorem component_over : v e j ≫ q = r q e j := by
  rw [v, actualReducedCurveComponentNormalizationMap, Sigma.ι_comp_desc, Category.assoc]

variable (hMark : ∀ k, s k ≫ q = 𝟙 _)

private abbrev I := vanishingIdeal (actualNormalizedComponentSpecialLocus q e s j hMark)

omit [IsAlgClosed K] in
private theorem special_over (p : originalNormalizedSpecialPoints q e s j) :
    p.val ≫ r q e j = 𝟙 _ := by
  have hp := p.property.1
  change p.val ≫ (v e j ≫ q) = 𝟙 _ at hp
  rw [component_over q e j] at hp
  exact hp

variable (a : Q q e j ≅ Q q e j)
  (ha : actualDualNumberClosedFibre (r q e j) ≫ a.hom =
    actualDualNumberClosedFibre (r q e j))
  (hBase : a.hom ≫ pullback.snd (r q e j) (base (K := K)) =
    pullback.snd (r q e j) (base (K := K)))

set_option maxHeartbeats 1700000 in
-- Compare exactly the chosen original branch sections and their quotient chart.
/-- Fixing all genuine normalized special points forces the original
affine displacement to take values in their reduced divisor ideal. -/
theorem actualNormalizedComponentDualNumber_displacement_mem_specialIdeal
    (hFix : ∀ p : originalNormalizedSpecialPoints q e s j,
      actualDualNumberMarkedSection (r q e j) p.val (special_over q e s j p) ≫ a.hom =
        actualDualNumberMarkedSection (r q e j) p.val (special_over q e s j p))
    (U : (N e j).affineOpens) (x : Γ(N e j, U.val)) :
    (actualOriginalAffineDualNumberCoordinateMap (r q e j) U a ha hBase (inl x)).snd ∈
      (I q e s j hMark).ideal U := by
  let p := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
  let i := actualReducedCurveComponentι (e j)
  let : IsFinite p := actualIntegralSchemeNormalizationMap_finite (i ≫ q)
  let : IsProper (r q e j) := inferInstanceAs (IsProper (p ≫ i ≫ q))
  let : IsReduced (I q e s j hMark).subscheme :=
    actualNormalizedComponentSpecialDivisor_isReduced q e s j hMark
  refine actualOriginalAffineDualNumber_displacement_mem_ideal (r q e j) a ha hBase
    (I q e s j hMark) ?_ U x
  intro σ hs
  let p := σ ≫ (I q e s j hMark).subschemeι
  have hp : p ≫ v e j ≫ q = 𝟙 _ := by
    rw [component_over q e j]
    exact hs
  have hSpecial : p ∈ originalNormalizedSpecialPoints q e s j :=
    (originalNormalizedSpecialPoints_iff_factors_specialDivisor q e s j hMark p hp).mpr
      ⟨σ, rfl⟩
  exact hFix ⟨p, hSpecial⟩

end WP.AlgebraicGeometry.MarkedCurves
