import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneConnectedChart

/-! Every comparison chart has a cover by integral normal affine patches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open ComplexEtale
local notation:max "pt " R:max => Spec (CommRingCat.of R)
namespace Normal
variable {W : Scheme.{0}} {d : ℕ}
structure Patch (W : Scheme.{0}) where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [closed : IsIntegrallyClosed R]
  [alg : Algebra ℂ R]
  i : pt R ⟶ W
  [imm : IsOpenImmersion i]

attribute [instance] Patch.ring Patch.domain Patch.closed Patch.alg Patch.imm

set_option maxHeartbeats 1200000 in
-- Pull back a connected component of the spectrum of global functions.
theorem patch [IsAffine W] (p : W ⟶ Space d) [Etale p] (x : W) :
    ∃ b : Patch W, x ∈ Set.range b.i := by
  let _ : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
  let B := Γ(W,⊤)
  let _ : IsNoetherianRing B := IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top W⟩
  obtain ⟨b,hb,hc⟩ := connected_away (B := B) (W.isoSpec.hom x)
  let C := Localization.Away b
  let u := Spec.algebraMap B C
  let i := u ≫ W.isoSpec.inv
  have hm : W.isoSpec.hom x ∈ Set.range u := by
    change W.isoSpec.hom x ∈ Set.range (PrimeSpectrum.comap (algebraMap B C))
    rw [PrimeSpectrum.localization_away_comap_range C b]
    exact hb
  obtain ⟨z,hz⟩ := hm
  let _ : Nontrivial C := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨z⟩
  obtain ⟨hd,hi⟩ := affine_normal (i ≫ p)
  let _ : Algebra ℂ C := (Spec.preimage (i ≫ p ≫ scalar d)).hom.toAlgebra
  refine ⟨⟨C,i⟩,z,?_⟩
  change W.isoSpec.inv (u z) = x
  rw [hz]
  rw [← Scheme.Hom.comp_apply,Iso.hom_inv_id]
  rfl

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
