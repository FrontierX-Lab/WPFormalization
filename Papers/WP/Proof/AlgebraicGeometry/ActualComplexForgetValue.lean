import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCanonicalTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCoefficientIdeal

/-! Regular maps between two line bundles and pullback of their actual coefficients. -/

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


open WP.Geometry.ModuleHomSheaf.UnitPullback

local notation "P" => Scheme.Modules.pullback

namespace Omega

variable {S T U X : Scheme.{0}} {M : S.Modules} {N : X.Modules}
    (h : M ⟶ unit S)
    {b : T ⟶ S} {c : U ⟶ S} {f : T ⟶ X} {v : U ⟶ X}
    (I : (P b).obj M ≅ (P f).obj N) (J : (P c).obj M ≅ (P v).obj N)

def value : (P f).obj N ⟶ unit T := I.inv ≫ (P b).map h ≫ (unitPullbackIso b).hom

theorem value_comp (x : U ⟶ T) (hb : x ≫ b = c) (hf : x ≫ f = v)
    (H : (P x).map I.hom ≫ (Scheme.Modules.pullbackComp x f).hom.app N ≫
      (Scheme.Modules.pullbackCongr hf).hom.app N =
      (Scheme.Modules.pullbackComp x b).hom.app M ≫
        (Scheme.Modules.pullbackCongr hb).hom.app M ≫ J.hom) :
    (Scheme.Modules.pullbackComp x f).hom.app N ≫
        (Scheme.Modules.pullbackCongr hf).hom.app N ≫ value h J =
      (P x).map (value h I) ≫ (unitPullbackIso x).hom := by
  subst c v
  rw [← cancel_epi ((P x).map I.hom), ← Category.assoc, ← Category.assoc,
    Category.assoc _ ((Scheme.Modules.pullbackComp x f).hom.app N),H]
  simp only [value,Category.assoc,Functor.map_comp,Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc,Iso.hom_inv_id,CategoryTheory.Functor.map_id,Category.id_comp]
  change (Scheme.Modules.pullbackComp x b).hom.app M ≫ (𝟙 _) ≫ _ =
    (P x).map ((P b).map h) ≫ _
  rw [Category.id_comp,← Category.assoc,← NatTrans.naturality,Category.assoc]
  congr 1
  rw [← cancel_epi ((Scheme.Modules.pullbackComp x b).inv.app (unit S)),
    Iso.inv_hom_id_app_assoc]
  exact (WP.Geometry.IntrinsicConormalMatching.unitPullback_comp x b).symm

theorem value_zero (x : U ⟶ T) :
    (P x).map (value h I) = 0 ↔ (P (x ≫ b)).map h = 0 := by
  simp only [value,Functor.map_comp]
  rw [← cancel_epi ((P x).map I.hom),comp_zero,← Functor.map_comp_assoc,Iso.hom_inv_id,
    CategoryTheory.Functor.map_id,Category.id_comp,
    ← cancel_mono ((P x).map (unitPullbackIso b).inv),
    zero_comp,Category.assoc,← Functor.map_comp,Iso.hom_inv_id,CategoryTheory.Functor.map_id,
    Category.comp_id,← cancel_mono ((Scheme.Modules.pullbackComp x b).hom.app _),zero_comp]
  change ((P b) ⋙ (P x)).map h ≫ _ = _ ↔ _
  rw [NatTrans.naturality,← cancel_epi ((Scheme.Modules.pullbackComp x b).hom.app M),comp_zero]

end Omega

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
