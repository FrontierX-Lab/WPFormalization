import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetOpenAdjoint
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCanonicalSpecialise
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkFibreValue

/-! Compatibility of original frames with reading after arbitrary base change. -/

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
local notation "P" => Scheme.Modules.pullback
local notation "J" => Scheme.Modules.pullbackPushforwardAdjunction
variable {X T S : Scheme.{0}} {M : X.Modules} {U : X.Opens}
    (m : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))

def Reads (t : T ⟶ X) (E : (P t).obj M ≅ unit T) : Prop :=
  ∀ ⦃V : X.Opens⦄ (h : V ≤ U) (x : Γ(M,V)),
    ((J t).homEquiv _ _ E.hom).app V x = t.app V (actualOpenFrameSections m h x)

theorem over_reads (g : T ⟶ U.toScheme) {t : T ⟶ X} (ht : t = g ≫ U.ι) :
    Reads m t (overFrame m g ht) := by
  intro V h x
  let E := overFrame m g ht
  have H := over_eval m g ht E.hom h x
  change _ = _ * T.presheaf.map _ (unitCoefficient (E.inv ≫ E.hom)) at H
  rw [Iso.inv_hom_id,show unitCoefficient (𝟙 (unit T)) = 1 from rfl,map_one,mul_one] at H
  exact H

variable {t : T ⟶ X} {E : (Scheme.Modules.pullback t).obj M ≅ unit T}

theorem adjoint_any (t : T ⟶ X) (a : (P t).obj M ⟶ unit T) (y : S ⟶ T) (V : X.Opens) (x : Γ(M,V)) :
    ((J (y ≫ t)).homEquiv _ _ ((Scheme.Modules.pullbackComp y t).inv.app M ≫
      (P y).map a ≫ (unitPullbackIso y).hom)).app V x =
        y.app (t ⁻¹ᵁ V) (((J t).homEquiv _ _ a).app V x) := by
  have hu : (J y).homEquiv _ _ (unitPullbackIso y).hom =
      SheafOfModules.unitToPushforwardObjUnit y.toRingCatSheafHom := Equiv.apply_symm_apply _ _
  rw [actualModulePullbackAdjoint_comp,CategoryTheory.Adjunction.homEquiv_naturality_left,hu,
    CategoryTheory.Adjunction.homEquiv_naturality_right]
  simp only [Scheme.Modules.Hom.comp_app,Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforward_map_app]
  rfl

theorem Reads.pull (h : Reads m t E) (y : S ⟶ T) {v : S ⟶ X}
    (e : y ≫ t = v) : Reads m v (readAt y e E) := by
  subst v
  intro V hV x
  change ((J (y ≫ t)).homEquiv _ _ (𝟙 _ ≫ (Scheme.Modules.pullbackComp y t).inv.app M ≫
    (P y).map E.hom ≫ (unitPullbackIso y).hom)).app V x = _
  rw [Category.id_comp,adjoint_any,h hV x]
  rfl

end Omega
end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
