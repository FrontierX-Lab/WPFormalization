import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphCentre

/-! Compose a conormal comparison with an arbitrary pullback-compatible adjunction. -/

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

local notation "Pbk" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase


theorem adjunction_chain {S T U V W X : Scheme.{0}}
    (σ : S ⟶ V) (τ : T ⟶ W) (η : U ⟶ X)
    (f : W ⟶ V) (b : T ⟶ S) (hf : τ ≫ f = b ≫ σ)
    (l : X ⟶ W) (a : U ⟶ T) (hl : η ≫ l = a ≫ τ)
    (j : X ⟶ V) (c : U ⟶ S) (hj : η ≫ j = c ≫ σ)
    (he : l ≫ f = j) (hc : a ≫ b = c)
    {Y : Scheme.{0}} (M : Y.Modules) (x : T ⟶ Y) (y : U ⟶ Y) (hx : a ≫ x = y)
    (I : conormal τ ≅ (Pbk x).obj M) (J : conormal η ≅ (Pbk y).obj M)
    (h : conormalMap τ η l a hl ≫ J.hom =
      (Pbk a).map I.hom ≫ (Scheme.Modules.pullbackComp a x).hom.app M ≫
        (Scheme.Modules.pullbackCongr hx).hom.app M) :
    (Pbk a).map (conormalMap σ τ f b hf ≫ I.hom) ≫
      (Scheme.Modules.pullbackComp a x).hom.app M ≫
        (Scheme.Modules.pullbackCongr hx).hom.app M =
    (Scheme.Modules.pullbackComp a b).hom.app (conormal σ) ≫
      (Scheme.Modules.pullbackCongr hc).hom.app (conormal σ) ≫
        conormalMap σ η j c hj ≫ J.hom := by
  rw [Functor.map_comp,Category.assoc,← h,← Category.assoc,
    conormal_chain σ τ η f b hf l a hl j c hj he hc,Category.assoc,Category.assoc]

end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
