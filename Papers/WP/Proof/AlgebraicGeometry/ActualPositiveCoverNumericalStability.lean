import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLogarithmicDualNonzero
import Papers.WP.Proof.AlgebraicGeometry.ActualPositiveCoverDualVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNumericalStabilityOfFiniteAutomorphisms
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNumericalStabilizerFinite

/-! Numerical stability detected by the logarithmic positive cover, without a
prior assumption on automorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus WP.Geometry.GroundSections
open WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.Geometry.ModuleHomSheaf.Pullback WP.Geometry.ModuleHomSheaf.LineFrame

namespace WP.AlgebraicGeometry.MarkedCurves.PositiveTest

open ValuedPower

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e i))
private abbrev r :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j) ≫ q


private abbrev v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j)

abbrev logLine (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q) :
    (N e j).Modules :=
  let _ := actualNormalizedComponent_isSeparated q e j hNodal
  let C := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let D := actualNormalizedComponentSpecialDivisorι q e s j hMark
  homSheaf (N e j) (ideal D) (actualCanonicalModuleAtlasLine C)

variable {L : X.Modules} {ι : Type} (O : ι → X.Opens) (A : Atlas L O)

set_option maxHeartbeats 1800000 in
-- Use the actual normalization map and its pullback on the marked line.
theorem rational_bound (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) (hO : iSup O = ⊤) (h : Positive O A)
    (α : (Scheme.Modules.pullback (v e j)).obj L ≅ logLine q e s j hMark hNodal)
    (hG : Module.finrank K (nativeStructureCohomology (r q e j) 1) = 0) :
    2 < Nat.card (originalNormalizedSpecialPoints q e s j) := by
  by_contra! hsmall
  apply actualNormalizedLogarithmicHomUnit_not_subsingleton_of_genus_zero
    q e s j hMark hNodal hDim hG hsmall
  let P := actualNormalizedComponentPrestableFieldFibre q e j hNodal
  let : IsProper (r q e j) := P.proper
  let : IsLocallyNoetherian (N e j) := LocallyOfFiniteType.isLocallyNoetherian (r q e j)
  let : CompactSpace ↥(N e j) := QuasiCompact.compactSpace_of_compactSpace (r q e j)
  let : IsNoetherian (N e j) := ⟨⟩
  let : IsFinite (actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))) :=
    actualIntegralSchemeNormalizationMap_finite (actualReducedCurveComponentι (e j) ≫ q)
  let B := actualRankOneFrame_pullback O A (v e j) α hO
  exact Positive.dual _ B (r q e j) P.dimension P.constants.surjective
    ((v e j).iSup_preimage_eq_top hO) (Positive.pull O A hO (v e j) α h)

variable [PreconnectedSpace X]

set_option maxHeartbeats 1500000 in
-- Compare the component indexed by the normalization coproduct to its intrinsic genus.
theorem numerical (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) {g : ℕ} (hRange : 2 < 2 * g + m)
    (hGenus : Module.finrank K (nativeStructureCohomology q 1) = g)
    (hO : iSup O = ⊤) (h : Positive O A)
    (α : ∀ k, Nonempty ((Scheme.Modules.pullback (v e k)).obj L ≅ logLine q e s k hMark hNodal)) :
    ActualNodalMarkedNumericalStability q e s := by
  intro k
  let b := Module.finrank K (nativeStructureCohomology (r q e k) 1)
  let T := originalNormalizedSpecialPoints q e s k
  change 2 < 2 * b + Nat.card T
  by_cases hb : b = 0
  · have hcard : 2 < Nat.card T := rational_bound q e s k O A hMark hNodal hDim hO h
      (α k).some hb
    omega
  by_cases h₁ : b = 1
  · let i := Sigma.ι (fun l ↦ actualIntegralSchemeNormalization
      (actualReducedCurveComponent (e l))) k
    have hi : i ≫ actualReducedCurveComponentNormalizationMap e = v e k := Sigma.ι_comp_desc _ _
    have hOne : Module.finrank K (nativeStructureCohomology
        ((i ≫ actualReducedCurveComponentNormalizationMap e) ≫ q) 1) = 1 := by
      rw [hi]
      unfold v
      rw [Category.assoc]
      exact h₁
    obtain ⟨x, hx⟩ := originalNormalizedSpecialPoints_nonempty_of_genus_one q e s hNodal hDim k
      hMark hRange hGenus hOne
    let _ : Nonempty T := ⟨⟨x, hx⟩⟩
    let _ := actualNormalizedComponentSpecialDivisor_finite q e s k hMark hNodal hDim
    let _ : Finite T := Finite.of_equiv _
      (actualNormalizedComponentSpecialDivisor_pointEquiv q e s k hMark hNodal hDim)
    have hp : 0 < Nat.card T := Nat.card_pos
    omega
  omega

theorem finite_aut (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) {g : ℕ} (hRange : 2 < 2 * g + m)
    (hGenus : Module.finrank K (nativeStructureCohomology q 1) = g)
    (hO : iSup O = ⊤) (h : Positive O A)
    (α : ∀ k, Nonempty ((Scheme.Modules.pullback (v e k)).obj L ≅ logLine q e s k hMark hNodal)) :
    Finite (MarkedFamilyIso q q s s) := by
  apply finite_actualNumericallyStableNodalMarkedAutomorphisms q e s hMark hNodal hDim
  intro k
  change 2 < 2 * Module.finrank K (nativeStructureCohomology ((v e k) ≫ q) 1) + _
  unfold v
  rw [Category.assoc]
  exact numerical q e s O A hMark hNodal hDim hRange hGenus hO h α k

end WP.AlgebraicGeometry.MarkedCurves.PositiveTest
