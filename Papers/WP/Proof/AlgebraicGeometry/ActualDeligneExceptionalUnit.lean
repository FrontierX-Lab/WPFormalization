import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedEndpointEnlargement
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableLogarithmicNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOneExceptionalShape

/-! A genus-zero normalized component with two remaining special points has trivial log line. -/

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

private theorem fills {A B : Type} {T : Type} [Subsingleton T] (f : A → B)
    (u v : T → B) (hf : Function.Injective f) (hcard : Nat.card A = 2)
    (h : Set.range f ⊆ Set.range u ∪ Set.range v) : Set.range f = Set.range u ∪ Set.range v := by
  have hne : ¬ (Set.range f).Subsingleton := by
    intro he
    let _ : Subsingleton A := ⟨fun a b => hf (he (Set.mem_range_self a)
      (Set.mem_range_self b))⟩
    have hne' : Nonempty A := Nat.card_pos_iff.mp (by omega : 0 < Nat.card A) |>.1
    have h1 : Nat.card A = 1 := Nat.card_eq_one_iff_exists.mpr
      ⟨hne'.some,fun _ => Subsingleton.elim _ _⟩
    omega
  have hsu : (Set.range u).Subsingleton :=
    fun _ ⟨x,hx⟩ _ ⟨y,hy⟩ => hx.symm.trans ((congrArg u (Subsingleton.elim x y)).trans hy)
  have hsv : (Set.range v).Subsingleton :=
    fun _ ⟨x,hx⟩ _ ⟨y,hy⟩ => hx.symm.trans ((congrArg v (Subsingleton.elim x y)).trans hy)
  refine Set.Subset.antisymm h ?_
  rintro z (hz|hz)
  · by_contra hn
    apply hne
    apply hsv.anti
    intro x hx
    exact (h hx).resolve_left (fun hm => hn (hsu hm hz ▸ hx))
  by_contra hn
  apply hne
  apply hsu.anti
  intro x hx
  exact (h hx).resolve_right (fun hm => hn (hsv hm hz ▸ hx))

set_option maxHeartbeats 2200000 in
-- Use the actual reduced divisor, whose cardinality already equals that of the endpoint pair.
theorem two_point_unit (hs : ∀ a, s a ≫ q = 𝟙 _) (hN : AtWorstNodal q)
    (hD : topologicalKrullDim X ≤ 1)
    (hG : Module.finrank K (nativeStructureCohomology (r q e j) 1) = 0)
    (hS : Nat.card (originalNormalizedSpecialPoints q e s j) = 2) :
    let _ := actualNormalizedComponent_isSeparated q e j hN
    let C := actualNormalizedComponentCanonicalModuleFrame q e j hN
    let d := actualNormalizedComponentSpecialDivisorι q e s j hs
    Nonempty (homSheaf (N e j) (ideal d) (actualCanonicalModuleAtlasLine C) ≅ unit (N e j)) := by
  let _ := actualNormalizedComponent_isSeparated q e j hN
  let C := actualNormalizedComponentCanonicalModuleFrame q e j hN
  let d := actualNormalizedComponentSpecialDivisorι q e s j hs
  let _ := actualNormalizedComponentSpecialDivisor_isReduced q e s j hs
  obtain ⟨E,hE,h⟩ := exists_actualNormalizedAtMostTwoProjectiveLine q e j s hs hN hD hG hS.le
  have hcard := Nat.card_congr
    (actualNormalizedComponentSpecialDivisor_pointEquiv q e s j hs hN hD)
  have hp := fills (d ≫ E.hom) (affinePoint K 0) (infinityPoint K)
    (d ≫ E.hom).isClosedEmbedding.injective (hcard.trans hS) h
  exact ⟨actualEndpointTwistUnitIso d
    (actualNormalizedComponentSpecialDivisor_effectiveCartier q e s j hs hN hD)
    (r q e j) E hE hp C⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
