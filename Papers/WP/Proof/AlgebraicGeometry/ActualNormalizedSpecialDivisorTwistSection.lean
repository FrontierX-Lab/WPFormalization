import Papers.WP.Proof.AlgebraicGeometry.ActualClosedDivisorTwistSection
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentSpecialDivisor
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentCanonicalFrames

/-! Nonzero sections of a line on the original normalized component
give nonzero sections of its actual branch-and-mark twist, with every
original special point a genuine zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev r := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j) ≫ q
private abbrev divisorι (hMark : ∀ k, s k ≫ q = 𝟙 _) :=
  actualNormalizedComponentSpecialDivisorι q e s j hMark

set_option maxHeartbeats 1600000 in
-- The exact pullback at a special point factors through the literal finite branch-and-mark scheme.
/-- The actual twist of an original normalized line by its finite
branch-and-mark divisor has a nonzero section vanishing at each
genuine special point whenever the original line has a nonzero section. -/
theorem actualNormalizedSpecialDivisorTwist_exists_nonzero_section_vanishing_at_special
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (hMark : ∀ k, s k ≫ q = 𝟙 _)
    {M : (N e j).Modules} {ι : Type} (U : ι → (N e j).Opens) (hU : iSup U = ⊤)
    (a : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj M)
    (t : unit (N e j) ⟶ M) (ht : t ≠ 0) :
    ∃ φ : ideal (divisorι q e s j hMark) ⟶ M,
      φ ≠ 0 ∧ ∀ p ∈ originalNormalizedSpecialPoints q e s j,
        (Scheme.Modules.pullback p).map φ = 0 := by
  let P := actualNormalizedComponentPrestableFieldFibre q e j hNodal
  let _ : IsProper (r q e j) := P.proper
  let D := actualNormalizedComponentSpecialDivisor q e s j hMark
  let δ := divisorι q e s j hMark
  let _ : Finite ↥D :=
    actualNormalizedComponentSpecialDivisor_finite q e s j hMark hNodal hDim
  have hTwist := actualFiniteClosedCurveTwist_section_nonzero_and_vanishes
    (r q e j) δ P.dimension U hU a t ht
  refine ⟨inclusion δ ≫ t, hTwist.1, ?_⟩
  intro p hp
  obtain ⟨v, hv⟩ :=
    (originalNormalizedSpecialPoints_iff_factors_specialDivisor q e s j hMark p hp.1).mp hp
  rw [← hv]
  exact actualClosedDivisorTwist_section_pullback_zero δ v t

end WP.AlgebraicGeometry.MarkedCurves
