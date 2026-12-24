import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphChain

/-! Pull the coefficient and the reading frame together, with an explicit equality of locations. -/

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


namespace Omega

variable {S T U X : Scheme.{0}} {M : S.Modules} {N : X.Modules}
    {b : T ⟶ S} {c : U ⟶ S} {f : T ⟶ X} {v : U ⟶ X}
    (x : U ⟶ T) (hf : x ≫ f = v) (E : (Pbk f).obj N ≅ unit T)

def readAt : (Pbk v).obj N ≅ unit U :=
  (Scheme.Modules.pullbackCongr hf).symm.app N ≪≫
    (Scheme.Modules.pullbackComp x f).symm.app N ≪≫
      (Pbk x).mapIso E ≪≫ unitPullbackIso x

theorem coefficient_at (h : M ⟶ unit S)
    (I : (Pbk b).obj M ≅ (Pbk f).obj N)
    (J : (Pbk c).obj M ≅ (Pbk v).obj N)
    (hb : x ≫ b = c)
    (H : (Pbk x).map I.hom ≫ (Scheme.Modules.pullbackComp x f).hom.app N ≫
      (Scheme.Modules.pullbackCongr hf).hom.app N =
      (Scheme.Modules.pullbackComp x b).hom.app M ≫
        (Scheme.Modules.pullbackCongr hb).hom.app M ≫ J.hom) :
    x.appTop (unitCoefficient (E.inv ≫ value h I)) =
      unitCoefficient ((readAt x hf E).inv ≫ value h J) := by
  rw [← unitCoefficient_pullback,Functor.map_comp,Category.assoc]
  apply congrArg unitCoefficient
  change _ = (((unitPullbackIso x).inv ≫ (Pbk x).map E.inv) ≫
    (Scheme.Modules.pullbackComp x f).hom.app N) ≫
    (Scheme.Modules.pullbackCongr hf).hom.app N ≫ value h J
  simp only [Category.assoc]
  rw [value_comp h I J x hb hf H]

end Omega

end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
