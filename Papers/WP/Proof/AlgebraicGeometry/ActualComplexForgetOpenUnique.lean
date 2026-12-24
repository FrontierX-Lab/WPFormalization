import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetOpenImage
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCanonicalSpecialise
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkFibreValue

/-! The original sections determine a geometric fibre frame uniquely. -/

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

variable {t : T ⟶ X} {E : (Scheme.Modules.pullback t).obj M ≅ unit T}

theorem Reads.unique (he : Reads m t E) {F : (P t).obj M ≅ unit T}
    (hf : Reads m t F) (ht : ⊤ ≤ t ⁻¹ᵁ U) : E = F := by
  have h := he.image m m hf (𝟙 M) le_rfl le_rfl ht
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at h
  have hc : unitCoefficient (E.inv ≫ F.hom) = 1 := by
    rw [h]
    change t.appLE U ⊤ ht (actualOpenFrameSections m le_rfl
      ((actualOpenFrameSections m le_rfl).symm 1)) = _
    rw [LinearEquiv.apply_symm_apply,map_one (t.appLE U ⊤ ht).hom]
  ext1
  rw [← cancel_epi E.inv,Iso.inv_hom_id]
  have hi : unitCoefficient (𝟙 (unit T)) = 1 := rfl
  ext V x
  rw [unitMapValue,unitMapValue,hi,hc]

end Omega
end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
