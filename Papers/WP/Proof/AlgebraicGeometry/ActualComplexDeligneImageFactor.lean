import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneImageCoefficient
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedLogarithmicInclusionNaturality

/-! The change of a logarithmic frame cancels against the same change of differentials. -/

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
local notation "P" => Scheme.Modules.pullback
local notation "a₀" => Scheme.ΓSpecIso (CommRingCat.of ℂ)
variable {X T : Scheme.{0}} {M L : X.Modules} {N W : T.Modules}
    (f : T ⟶ X) (a : (P f).obj M ≅ N) (b : (P f).obj L ≅ W)
    (u : M ⟶ L) (v : N ⟶ W) (y : k ⟶ T)
    (E : (P (y ≫ f)).obj L ≅ unit k) (B : (P y).obj W ≅ unit k)

local notation "I" => CategoryTheory.Functor.map (P (y ≫ f)) u
local notation "J" => CategoryTheory.Functor.map (P y) v
local notation "C" l => NatTrans.app (Iso.inv (Scheme.Modules.pullbackComp y f)) l

theorem inclusion_square (h : (P f).map u ≫ b.hom = a.hom ≫ v) :
    (C M) ≫ (P y).map a.hom ≫ J = I ≫ (C L) ≫ (P y).map b.hom := by
  rw [← Functor.map_comp,← h,Functor.map_comp,← Category.assoc]
  have he := (Scheme.Modules.pullbackComp y f).inv.naturality u
  rw [Functor.comp_map] at he
  rw [← he,Category.assoc]

theorem coefficient_factor (h : (P f).map u ≫ b.hom = a.hom ≫ v)
    [IsIso ((P (y ≫ f)).map u)] [IsIso ((P y).map v)]
    (d : (P y).obj N ⟶ unit k) :
    (a₀).hom (unitCoefficient (E.inv ≫ (C L) ≫ (P y).map b.hom ≫ B.hom)) *
      (a₀).hom (unitCoefficient ((asIso (J) ≪≫ B).inv ≫ d)) =
    (a₀).hom (unitCoefficient ((asIso (I) ≪≫ E).inv ≫ (C M) ≫ (P y).map a.hom ≫ d)) := by
  rw [← map_mul (a₀).hom.hom,← unitCoefficient_comp]
  have ht : (C L) ≫ (P y).map b.hom ≫ inv (J) =
      inv (I) ≫ (C M) ≫ (P y).map a.hom := by
    rw [← cancel_mono (J)]
    simp only [Category.assoc,IsIso.inv_hom_id,Category.comp_id,
      inclusion_square f a b u v y h,IsIso.inv_hom_id_assoc]
  simp only [Iso.trans_inv,asIso_inv,Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((P y).map b.hom),
    ← Category.assoc (C L),ht]
  simp only [Category.assoc]

end Omega
end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
