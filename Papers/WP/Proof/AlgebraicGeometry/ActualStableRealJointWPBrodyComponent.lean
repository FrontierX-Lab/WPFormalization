import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodySpecial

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

theorem component_plane [PreconnectedSpace X] [Finite (MarkedFamilyIso q q s s)]
    (hn : AtWorstNodal q) (hd : topologicalKrullDim X ≤ 1) (hs : ∀ i, s i ≫ q = 𝟙 _)
    (hr : 2 < 2 * g + n) (hg : Module.finrank ℂ (nativeStructureCohomology q 1) = g)
    (h : ∃ x, ¬ SmoothAt q x) (a : ℂ → Point ((N) j)) (ha : ∀ z, Plot a z)
    (hb : ∀ z, (a z ≫ (ν)) ≫ q = 𝟙 _) (ho : ∀ z, SmoothAt q ((a z ≫ (ν)) (o)))
    (he : ∀ z i, a z ≫ (ν) ≠ s i) (z : ℂ) : a z = a 0 := by
  let P := actualNormalizedComponentPrestableFieldFibre q e j hn
  let r := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j) ≫ q
  have hv : (ν) ≫ q = r := by
    rw [actualReducedCurveComponentNormalizationMap,Sigma.ι_comp_desc,Category.assoc]
  let _ : SmoothOfRelativeDimension 1 r :=
    actualReducedCurveComponentNormalization_smoothOfRelativeDimension q hn e j
  let Z := actualNormalizedComponentSpecialDivisor q e s j hs
  let _ : Finite ↥Z := actualNormalizedComponentSpecialDivisor_finite q e s j hs hn hd
  let E := actualNormalizedComponentSpecialDivisor_pointEquiv q e s j hs hn hd
  let _ : Nonempty ↥(S) := (special_nonempty q e s j hn hd h).to_subtype
  let _ : Nonempty ↥Z := ⟨E.symm (Classical.arbitrary _)⟩
  let t := (Finite.equivFin ↥Z).symm.trans E
  let v := fun i => (t i).val
  have hh := actualNormalizedStableLogarithmicDegreeBound q e s j hn hd hs hr hg
  have hm i : v i ≫ r = 𝟙 _ := by
    rw [← hv]
    exact (t i).property.1
  refine plane_model r P v hm (Subtype.val_injective.comp t.injective) Nat.card_pos hh a ha
    (fun w => ?_) (fun w i hi => ?_) z
  · rw [← hv,← Category.assoc]
    exact hb w
  apply special_excluded q e s j (a w) (ho w) (he w)
  rw [hi]
  exact (t i).property

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
