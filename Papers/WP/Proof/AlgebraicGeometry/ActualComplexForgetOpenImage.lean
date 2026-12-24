import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetOpenTop
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCanonicalSpecialise
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkFibreValue

/-! Values of arbitrary morphisms between two framed modules. -/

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

theorem Reads.image (he : Reads m t E)
    {N : X.Modules} {W : X.Opens} (l : N.over W ≅ SheafOfModules.unit (X.ringCatSheaf.over W))
    {F : (P t).obj N ≅ unit T} (hf : Reads l t F)
    (φ : M ⟶ N) {V : X.Opens} (hm : V ≤ U) (hl : V ≤ W) (ht : ⊤ ≤ t ⁻¹ᵁ V) :
    unitCoefficient (E.inv ≫ (P t).map φ ≫ F.hom) =
      t.appLE V ⊤ ht (actualOpenFrameSections l hl
        (φ.app V ((actualOpenFrameSections m hm).symm 1))) := by
  have h := he.top m ((P t).map φ ≫ F.hom) hm ht ((actualOpenFrameSections m hm).symm 1)
  rw [CategoryTheory.Adjunction.homEquiv_naturality_left,
    LinearEquiv.apply_symm_apply,map_one (t.appLE V ⊤ ht).hom,one_mul] at h
  rw [← h,Scheme.Modules.Hom.comp_app]
  change T.presheaf.map (homOfLE ht).op (((J t).homEquiv _ _ F.hom).app V _) = _
  rw [hf hl]
  rfl

theorem exists_reads (t : T ⟶ X) (ht : ⊤ ≤ t ⁻¹ᵁ U) :
    ∃ E, Reads m t E := by
  have hr : Set.range t ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact ht (Set.mem_univ x)
  exact ⟨_,over_reads m (IsOpenImmersion.lift U.ι t hr)
    (IsOpenImmersion.lift_fac _ _ _).symm⟩

end Omega
end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
