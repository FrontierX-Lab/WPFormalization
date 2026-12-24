import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphReading
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCanonicalSpecialise
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkFibreValue

/-! Reading an arbitrary original open frame on the moving graph. -/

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

theorem open_scheme :
    actualOpenFrame_pullbackIso m =
      (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app M ≪≫
        unitFrameToScheme X M U m := by
  ext1
  simp only [actualOpenFrame_pullbackIso,unitFrameToScheme,
    WP.Geometry.ModuleHomSheaf.LineFrame.schemeOverIso,
    Iso.trans_hom,Category.assoc]
  rfl

theorem open_scheme_app {V : X.Opens} (h : V ≤ U) (x : Γ(M, V)) :
    (unitFrameToScheme X M U m).hom.app (U.ι ⁻¹ᵁ V)
      (M.presheaf.map (homOfLE (U.ι.image_preimage_le V)).op x) =
      U.ι.app V (actualOpenFrameSections m h x) := by
  rw [unitFrameToScheme_app,Scheme.Opens.ι_app]
  exact actualOpenFrameSections_restrict m h (U.ι.image_preimage_le V) x

end Omega
end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
