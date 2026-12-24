import Papers.WP.Proof.AlgebraicGeometry.ActualSubdivisorLogarithmicDual
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedEndpointEnlargement

/-! Nonvanishing on an unstable rational component with at most two special points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus WP.Geometry.GroundSections
open WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.Geometry.ModuleHomSheaf.Pullback WP.Geometry.ModuleHomSheaf.LineFrame

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e i))
private abbrev r :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j) ≫ q

set_option maxRecDepth 2800 in
set_option maxHeartbeats 2500000 in
-- Work over one common nonempty frame for both divisors and the canonical module.
/-- On a rational normalized component carrying at most two distinct special
points, the actual logarithmic line has a nonzero map to the unit. -/
theorem actualNormalizedLogarithmicHomUnit_not_subsingleton_of_genus_zero
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1)
    (hG : Module.finrank K (nativeStructureCohomology (r q e j) 1) = 0)
    (hS : Nat.card (originalNormalizedSpecialPoints q e s j) ≤ 2) :
    let _ := actualNormalizedComponent_isSeparated q e j hNodal
    let C := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
    let D := actualNormalizedComponentSpecialDivisorι q e s j hMark
    ¬ Subsingleton (homSheaf (N e j) (ideal D) (actualCanonicalModuleAtlasLine C) ⟶
      unit (N e j)) := by
  let _ := actualNormalizedComponent_isSeparated q e j hNodal
  let C := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let D := actualNormalizedComponentSpecialDivisorι q e s j hMark
  let M := actualCanonicalModuleAtlasLine C
  let _ : IsReduced (actualNormalizedComponentSpecialDivisor q e s j hMark) :=
    actualNormalizedComponentSpecialDivisor_isReduced q e s j hMark
  obtain ⟨E, Z, d, hE, hd, hZ, hsub, hpair, hreg⟩ :=
    exists_actualNormalizedEndpointEnlargement q e j s hMark hNodal hDim hG hS
  let T := actualEndpointTwistUnitIso d hreg (r q e j) E hE hpair C
  let x := genericPoint (N e j)
  obtain ⟨U, hU, ⟨a⟩⟩ := actualNormalizedComponentSpecialDivisorIdeal_rankOneFrames q e s j
    hMark hNodal hDim x
  obtain ⟨V, hV, ⟨b⟩⟩ := hreg.frames d x
  let W := U.val ⊓ V.val ⊓ (C x).originalOpen
  let _ : Nonempty W := ⟨⟨x, ⟨hU, hV⟩, (C x).originalOpen_mem⟩⟩
  let A := actualOpenFrame_restrict (show W ≤ U.val from inf_le_left.trans inf_le_left) a
  let B := actualOpenFrame_restrict (show W ≤ V.val from inf_le_left.trans inf_le_right) b
  let H := actualOpenFrame_restrict (show W ≤ (C x).originalOpen from inf_le_right)
    (actualOpenFrame_ofScheme (actualCanonicalModuleAtlasLine_frame C x))
  exact actualSubdivisorLogarithmicDual_not_subsingleton D d hsub M T W B (A ≪≫ H.symm)

end WP.AlgebraicGeometry.MarkedCurves
