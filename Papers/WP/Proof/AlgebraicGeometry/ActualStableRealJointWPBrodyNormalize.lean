import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyIso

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

theorem normalized_lift {a : ℂ → Point X} (ha : ∀ z, Plot a z)
    (ho : ∀ z, SmoothAt q (a z (o))) :
    ∃ (j : Fin (m + 1)) (b : ℂ → Point ((N) j)), (∀ z, Plot b z) ∧
      ∀ z, b z ≫ Sigma.ι (N) j ≫ (π) = a z := by
  let f := (actualGenericStalkCoproductMap X).fromNormalization
  have hh z : ∃ (T : Scheme.{0}) (_ : IsAffine T) (i : T ⟶ X) (_ : IsOpenImmersion i),
      a z (o) ∈ Set.range i ∧ IsIso (pullback.snd f i) := by
    obtain ⟨R,hR,i,hi,w,hw,hf⟩ := actualGenericStalkNormalization_smoothAffine_isIso q (ho z)
    exact ⟨_,inferInstance,i,hi,⟨w,hw⟩,hf⟩
  obtain ⟨c,hc,he⟩ := Plot.lift_iso f ha hh
  let d := fun z => c z (o)
  have hd : Continuous d := Plot.continuous hc
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp
    ((actualNormalizationComponentι_iSup_opensRange q e).symm ▸ Opens.mem_top (d 0))
  let r := actualNormalizationComponentι q e j
  have hs : IsClopen (d ⁻¹' Set.range r) :=
    ⟨(actualNormalizationComponentι_isClosed_range q e j).preimage hd,
      r.isOpenEmbedding.isOpen_range.preimage hd⟩
  have hv : ∀ z, c z (o) ∈ Set.range r := Set.eq_univ_iff_forall.mp (hs.eq_univ ⟨0,hj⟩)
  obtain ⟨b,hb,hb'⟩ := Plot.lift_along r hc hv
  have hr : r ≫ f = Sigma.ι (N) j ≫ (π) := by
    unfold r actualNormalizationComponentι
    rw [show f = _ from (actualGenericStalkNormalization_componentsIso_over e q).symm,
      Category.assoc,Iso.inv_hom_id_assoc]
  exact ⟨j,b,hb,fun z => by rw [← hr,← Category.assoc,hb',he]⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
