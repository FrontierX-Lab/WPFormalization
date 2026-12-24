import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphRetarget

/-! Retarget an isomorphism before pulling it to a fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "P" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase
local notation "omegaBase" => actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase


theorem slide {X A B : Scheme.{0}} (x : B ⟶ A)
    {b c : A ⟶ X} {y : B ⟶ X} (h : b = c) (k : x ≫ b = y) (j : x ≫ c = y)
    (M : X.Modules) {N : A.Modules} (e : N ≅ (P b).obj M) :
    (P x).map e.hom ≫
      ((Scheme.Modules.pullbackComp x b).app M).hom ≫
      ((Scheme.Modules.pullbackCongr k).app M).hom =
    (P x).map (e ≪≫ (Scheme.Modules.pullbackCongr h).app M).hom ≫
      (Scheme.Modules.pullbackComp x c).hom.app M ≫
      (Scheme.Modules.pullbackCongr j).hom.app M := by
  subst c
  rw [Iso.trans_hom]
  change _ = (P x).map (e.hom ≫ 𝟙 _) ≫ _
  rw [Category.comp_id]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction
