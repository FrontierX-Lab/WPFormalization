import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSpecializedPair
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionImage

/-! Composition of the adjoint of a line comparison with a final reading. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open WP.Geometry.ModuleHomSheaf.UnitPullback Position
open Deligne.Adjunction


namespace Omega
open Opposite WP.Geometry.ModuleHomSheaf.Gluing
open Deligne.Coefficients
local notation "P" => Scheme.Modules.pullback
local notation "J" => Scheme.Modules.pullbackPushforwardAdjunction
variable {X T S : Scheme.{0}} {M : X.Modules} {N : T.Modules}
    (f : T ⟶ X) (b : (P f).obj M ≅ N)
    {y : S ⟶ T} {E : (Scheme.Modules.pullback (y ≫ f)).obj M ≅ unit S}
    {B : (Scheme.Modules.pullback y).obj N ≅ unit S}

theorem image_adjoint (e : (P y).obj N ⟶ unit S) (U : X.Opens) (x : Γ(M,U)) :
    ((J (y ≫ f)).homEquiv _ _ ((Scheme.Modules.pullbackComp y f).inv.app M ≫
      (P y).map b.hom ≫ e)).app U x =
        ((J y).homEquiv _ _ e).app (f ⁻¹ᵁ U) (((J f).homEquiv _ _ b.hom).app U x) := by
  rw [actualModulePullbackAdjoint_comp,CategoryTheory.Adjunction.homEquiv_naturality_left,
    CategoryTheory.Adjunction.homEquiv_naturality_right]
  simp only [Scheme.Modules.Hom.comp_app,Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforward_map_app]
  rfl

theorem image_restrict (e : (P y).obj N ⟶ unit S) {U : X.Opens} (x : Γ(M,U))
    {V : T.Opens} (k₁ : V ≤ f ⁻¹ᵁ U) (hk : ⊤ ≤ y ⁻¹ᵁ V) :
    S.presheaf.map (homOfLE (hk.trans (y.preimage_mono k₁))).op
      (((J (y ≫ f)).homEquiv _ _ ((Scheme.Modules.pullbackComp y f).inv.app M ≫
        (P y).map b.hom ≫ e)).app U x) =
    S.presheaf.map (homOfLE hk).op
      (((J y).homEquiv _ _ e).app V (imageOf f b k₁ x)) := by
  let t := ((J f).homEquiv _ _ b.hom).app U x
  let l := (J y).homEquiv _ _ e
  have hv : l.app V (imageOf f b k₁ x) =
      S.presheaf.map (homOfLE (y.preimage_mono k₁)).op (l.app (f ⁻¹ᵁ U) t) :=
    PresheafOfModules.naturality_apply l.val (homOfLE k₁).op t
  rw [image_adjoint,hv]
  rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
  rfl

end Omega
end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
