import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphMovingNatural
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMovingAdjunction
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphScalar

/-! Substitute equal sections in the target of a composite pullback. -/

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


theorem retarget {X A B : Scheme.{0}} (x : B ⟶ A)
    {b c : A ⟶ X} {y : B ⟶ X} (h : b = c) (k : x ≫ b = y) (j : x ≫ c = y)
    (M : X.Modules) :
    (P x).map ((Scheme.Modules.pullbackCongr h).hom.app M) ≫
      (Scheme.Modules.pullbackComp x c).hom.app M ≫
      (Scheme.Modules.pullbackCongr j).hom.app M =
    (Scheme.Modules.pullbackComp x b).hom.app M ≫
      (Scheme.Modules.pullbackCongr k).hom.app M := by
  subst c
  change (P x).map (𝟙 _) ≫ _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction
