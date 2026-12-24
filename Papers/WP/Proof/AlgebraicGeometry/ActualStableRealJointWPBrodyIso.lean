import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyWindow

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

open Filter _root_.Topology

variable {Y W : Scheme.{0}} {a : ℂ → Point X}
local notation "o" => IsLocalRing.closedPoint ℂ

theorem lift_iso (f : W ⟶ X) (i : Y ⟶ X) [IsIso (pullback.snd f i)]
    (b : Point W) (v : Point Y) (he : b ≫ f = v ≫ i) :
    b = v ≫ inv (pullback.snd f i) ≫ pullback.fst f i := by
  let t := pullback.lift b v he
  have ht : t = v ≫ inv (pullback.snd f i) := by
    apply (cancel_mono (pullback.snd f i)).mp
    rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]
    exact pullback.lift_snd _ _ _
  rw [← Category.assoc,← ht]
  exact (pullback.lift_fst _ _ _).symm

theorem Plot.lift_iso (f : W ⟶ X) (h : ∀ z, Plot a z)
    (hp : ∀ z, ∃ (T : Scheme.{0}) (_ : IsAffine T) (i : T ⟶ X) (_ : IsOpenImmersion i),
      a z (o) ∈ Set.range i ∧ IsIso (pullback.snd f i)) :
    ∃ b : ℂ → Point W, (∀ z, Plot b z) ∧ ∀ z, b z ≫ f = a z := by
  have hb (z) : ∃ b : Point W, b ≫ f = a z := by
    obtain ⟨T,_,i,hi,ht,hf⟩ := hp z
    obtain ⟨t,he⟩ := lift_at i _ ht
    refine ⟨t ≫ inv (pullback.snd f i) ≫ pullback.fst f i,?_⟩
    rw [Category.assoc,Category.assoc,pullback.condition,IsIso.inv_hom_id_assoc,he]
  choose b he using hb
  refine ⟨b,fun z => ?_,he⟩
  obtain ⟨T,hT,i,hi,ht,hf⟩ := hp z
  obtain ⟨t,he'⟩ := lift_at i _ ht
  obtain ⟨c,hc,hc'⟩ := (h z).lift i he'
  refine ⟨T,hT,inv (pullback.snd f i) ≫ pullback.fst f i,c,hc,?_⟩
  filter_upwards [hc'] with w hw
  exact (Brody.lift_iso f i _ _ ((he w).trans hw.symm)).symm

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
