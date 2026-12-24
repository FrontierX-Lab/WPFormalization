import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneExceptionalUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPositiveGenusLogarithmicZero

/-! A positively marked normalized component has a genuine nonzero section with a zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.AlgebraicGeometry.CurveGenus

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
    (q : X ⟶ pt K) [IsProper q] {g m n : ℕ}
    (e : Fin (n + 1) ≃ IrreducibleComponent X) (s : Fin m → (pt K ⟶ X)) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev r := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j) ≫ q

set_option maxHeartbeats 1700000 in
-- Use the numerical bound on this component, without imposing stability elsewhere.
theorem positive_zero (hs : ∀ a, s a ≫ q = 𝟙 _) (hN : AtWorstNodal q)
    (hD : topologicalKrullDim X ≤ 1)
    (h : 2 < 2 * Module.finrank K (nativeStructureCohomology (r q e j) 1) +
      Nat.card (originalNormalizedSpecialPoints q e s j)) :
    let _ := actualNormalizedComponent_isSeparated q e j hN
    let C := actualNormalizedComponentCanonicalModuleFrame q e j hN
    let d := actualNormalizedComponentSpecialDivisorι q e s j hs
    Nonempty (ActualLineRationalZero (r q e j)
      (homSheaf (N e j) (ideal d) (actualCanonicalModuleAtlasLine C))) := by
  let _ := actualNormalizedComponent_isSeparated q e j hN
  let C := actualNormalizedComponentCanonicalModuleFrame q e j hN
  let d := actualNormalizedComponentSpecialDivisorι q e s j hs
  let L := homSheaf (N e j) (ideal d) (actualCanonicalModuleAtlasLine C)
  change Nonempty (ActualLineRationalZero (r q e j) L)
  let _ : IsProper (r q e j) := (actualNormalizedComponentPrestableFieldFibre q e j hN).proper
  let _ : JacobsonSpace ↥(N e j) := LocallyOfFiniteType.jacobsonSpace (r q e j)
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Z := Set.univ (α := N e j))
    Set.univ_nonempty isClosed_univ.isLocallyClosed
  let p := pointOfClosedPoint (r q e j) x hx
  have hp := pointOfClosedPoint_comp (r q e j) x hx
  let a := Module.finrank K (nativeStructureCohomology (r q e j) 1)
  change 2 < 2 * a + _ at h
  by_cases hz : a = 0
  · have hpts : 3 ≤ Nat.card ↥(actualNormalizedComponentSpecialDivisor q e s j hs) := by
      rw [Nat.card_congr (actualNormalizedComponentSpecialDivisor_pointEquiv q e s j hs hN hD)]
      omega
    obtain ⟨t,ht,htz⟩ := exists_actualNormalizedSpecialDivisorLogarithmicSection_zeroAtRationalPoint
      q e s j hs hN hD hpts p hp
    exact ⟨⟨p,hp,t,ht,htz⟩⟩
  by_cases h1 : a = 1
  · have hc : 0 < Nat.card (originalNormalizedSpecialPoints q e s j) := by omega
    obtain ⟨⟨z,hz'⟩⟩ := (Nat.card_pos_iff.mp hc).1
    have hr : z ≫ r q e j = 𝟙 _ := by
      let v := Sigma.ι (fun l =>
        actualIntegralSchemeNormalization (actualReducedCurveComponent (e l))) j ≫
        actualReducedCurveComponentNormalizationMap e
      have he : z ≫ v ≫ q = 𝟙 _ := hz'.1
      have hEq : v ≫ q = r q e j := by
        unfold v
        rw [actualReducedCurveComponentNormalizationMap, Sigma.ι_comp_desc, Category.assoc]
      rw [hEq] at he
      exact he
    obtain ⟨t,ht,htz⟩ :=
      exists_actualNormalizedLogarithmicSection_zeroAtSpecialPoint_of_positive_genus
      q e s j hs hN hD (show 0 < a by omega) z hz'
    exact ⟨⟨z,hr,t,ht,htz⟩⟩
  obtain ⟨t,ht,htz⟩ :=
    exists_actualNormalizedLogarithmicSection_zeroAtRationalPoint_of_genus_ge_two
    q e s j hs hN hD (show 2 ≤ a by omega) p hp
  exact ⟨⟨p,hp,t,ht,htz⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
