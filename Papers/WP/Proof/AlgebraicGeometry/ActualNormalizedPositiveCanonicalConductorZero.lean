import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedUnmarkedComponentCanonicalZero
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedSpecialDivisorLogarithmicDimension

/-! Positive canonical conductor degree on an original normalized
component gives an actual rational zero of its conductor-twisted line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev p := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
private abbrev i := actualReducedCurveComponentι (e j)
private abbrev r := p e j ≫ i e j ≫ q
private abbrev s : Fin 0 → (Spec (CommRingCat.of K) ⟶ X) := Fin.elim0
private abbrev hs : ∀ k : Fin 0, s k ≫ q = 𝟙 _ := fun k => Fin.elim0 k
private abbrev D := actualNormalizedComponentSpecialDivisor q e s j (hs q)
private abbrev d := actualNormalizedComponentSpecialDivisorι q e s j (hs q)

set_option maxRecDepth 4200 in
set_option maxHeartbeats 5100000 in
-- The three original normalized genus cases use their actual special-divisor sections.
include hDim in
/-- Positive numerical degree for the actual unmarked special divisor
gives a nonzero section with a rational zero on its actual conductor twist. -/
theorem exists_actualNormalizedPositiveCanonicalConductor_rationalZero
    (hDegree : 2 < 2 * Module.finrank K (nativeStructureCohomology (r q e j) 1) +
      Nat.card (originalNormalizedSpecialPoints q e s j)) :
    let _ := actualNormalizedComponent_isSeparated q e j hNodal
    let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
    Nonempty (ActualLineRationalZero (r q e j)
      (actualNormalizedComponentConductorTwist q e j (actualCanonicalModuleAtlasLine A))) := by
  let _ := actualNormalizedComponent_isSeparated q e j hNodal
  let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let M := actualCanonicalModuleAtlasLine A
  let L := homSheaf (N e j) (ideal (d q e j)) M
  let _ : IsFinite (p e j) := actualIntegralSchemeNormalizationMap_finite (i e j ≫ q)
  let _ : LocallyOfFiniteType (r q e j) :=
    inferInstanceAs (LocallyOfFiniteType (p e j ≫ i e j ≫ q))
  let _ : JacobsonSpace (N e j) := LocallyOfFiniteType.jacobsonSpace (r q e j)
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Z := Set.univ (α := N e j))
    Set.univ_nonempty isClosed_univ.isLocallyClosed
  let t := pointOfClosedPoint (r q e j) x hx
  have ht : t ≫ r q e j = 𝟙 _ := pointOfClosedPoint_comp (r q e j) x hx
  have hZero : Nonempty (ActualLineRationalZero (r q e j) L) := by
    let g := Module.finrank K (nativeStructureCohomology (r q e j) 1)
    let C := originalNormalizedSpecialPoints q e s j
    change 2 < 2 * g + Nat.card C at hDegree
    by_cases hg : 2 ≤ g
    · obtain ⟨v, hv, hvt⟩ :=
      exists_actualNormalizedLogarithmicSection_zeroAtRationalPoint_of_genus_ge_two
        q e s j (hs q) hNodal hDim hg t ht
      exact ⟨⟨t, ht, v, hv, hvt⟩⟩
    by_cases h₁ : g = 1
    · have hSize : 0 < Nat.card C := by omega
      have hExists : Nonempty C := by
        by_contra hn
        let _ : IsEmpty C := not_nonempty_iff.mp hn
        simp at hSize
      obtain ⟨⟨x, hx⟩⟩ := hExists
      have hx₀ : x ≫ r q e j = 𝟙 _ := by
        let μ := Sigma.ι (fun k => actualIntegralSchemeNormalization
          (actualReducedCurveComponent (e k))) j ≫ actualReducedCurveComponentNormalizationMap e
        have hμ : μ = p e j ≫ i e j := Sigma.ι_comp_desc _ _
        have hx₁ : x ≫ μ ≫ q = 𝟙 _ := hx.1
        rwa [hμ, Category.assoc (p e j)] at hx₁
      obtain ⟨v, hv, hvx⟩ :=
        exists_actualNormalizedLogarithmicSection_zeroAtSpecialPoint_of_positive_genus
        q e s j (hs q) hNodal hDim (by omega : 0 < g) x hx
      exact ⟨⟨x, hx₀, v, hv, hvx⟩⟩
    have hPts : 3 ≤ Nat.card ↥(D q e j) := by
      rw [Nat.card_congr (actualNormalizedComponentSpecialDivisor_pointEquiv q e s j (hs q)
        hNodal hDim)]
      change 3 ≤ Nat.card C
      omega
    obtain ⟨v, hv, hvt⟩ :=
      exists_actualNormalizedSpecialDivisorLogarithmicSection_zeroAtRationalPoint
      q e s j (hs q) hNodal hDim hPts t ht
    exact ⟨⟨t, ht, v, hv, hvt⟩⟩
  obtain ⟨v⟩ := hZero
  obtain ⟨J⟩ := exists_actualNormalizedUnmarkedComponent_specialIdealIso q e s j (hs q) hNodal
    (fun k => Fin.elim0 k)
  let B : L ≅ actualNormalizedComponentConductorTwist q e j M :=
    WP.Geometry.ModuleHomSheaf.Pullback.homIso (N e j) J.symm (Iso.refl M)
  let a := v.value ≫ B.hom
  have ha : a ≠ 0 := by
    intro h
    apply v.value_ne_zero
    apply (cancel_mono B.hom).mp
    calc
      v.value ≫ B.hom = 0 := h
      _ = 0 ≫ B.hom := by simp
  have hz : (Scheme.Modules.pullback v.point).map a = 0 := by
    rw [show a = v.value ≫ B.hom from rfl, Functor.map_comp, v.value_pullback_zero, zero_comp]
  exact ⟨⟨v.point, v.point_over, a, ha, hz⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
