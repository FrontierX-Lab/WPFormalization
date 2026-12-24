import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyModel

/-! Stable marked models of the punctured normalization components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

variable [IsReduced X] [IsNoetherian X] (q : X ⟶ k₀) [IsProper q] {m : ℕ}
    (e : Fin (m + 1) ≃ IrreducibleComponent X) (s : Fin n → Point X) (j : Fin (m + 1))
local notation "N" => fun t => actualIntegralSchemeNormalization (actualReducedCurveComponent (e t))
local notation "π" => actualReducedCurveComponentNormalizationMap e
local notation "ν" => Sigma.ι (N) j ≫ (π)
local notation "S" => originalNormalizedSpecialPoints q e s j
local notation "o" => IsLocalRing.closedPoint ℂ

theorem special_nonempty [PreconnectedSpace X] (hn : AtWorstNodal q)
    (hd : topologicalKrullDim X ≤ 1) (h : ∃ x, ¬ SmoothAt q x) :
    (S).Nonempty := by
  by_cases hm : 0 < m
  · exact originalNormalizedSpecialPoints_nonempty_of_multiple_components q e s hn hd j hm
  obtain ⟨x,hx⟩ := h
  apply originalNormalizedSpecialPoints_nonempty_of_meets_singular q e s hn hd j
  rw [actualNodalSingularι_range]
  refine ⟨x,?_,hx⟩
  have hX : x ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
  obtain ⟨Y,hY,hxY⟩ := hX
  obtain ⟨t,ht⟩ := e.surjective ⟨Y,hY⟩
  have he : t = j := Fin.ext (by have h₁ := t.isLt; have h₂ := j.isLt; omega)
  rw [he] at ht
  exact (congrArg Subtype.val ht).symm ▸ hxY

theorem special_excluded (x : Point ((N) j))
    (hx : SmoothAt q ((x ≫ (ν)) (o))) (ho : ∀ i, x ≫ (ν) ≠ s i) : x ∉ (S) := by
  rintro ⟨_,⟨r,hr⟩ | ⟨i,hi⟩⟩
  · let f := (actualGenericStalkCoproductMap X).fromNormalization
    let d := actualNodalSingularι q
    let b := pullback.snd f d
    have he : x ≫ (ν) = r ≫ b ≫ d := by
      rw [← Category.assoc,hr,Category.assoc,Category.assoc,
        actualGenericStalkNormalization_componentsIso_over, pullback.condition]
    have hmem : (x ≫ (ν)) (o) ∈ Set.range (actualNodalSingularι q) := by
      rw [he,← Category.assoc]
      exact ⟨_,rfl⟩
    rw [actualNodalSingularι_range] at hmem
    exact hmem hx
  exact ho i hi

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
