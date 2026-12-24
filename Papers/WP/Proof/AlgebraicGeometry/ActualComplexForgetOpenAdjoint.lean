import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetOpenScheme
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCanonicalSpecialise
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkFibreValue

/-! An adjoint formula for a reading over the original chart. -/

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
    (g : T ⟶ U.toScheme) {t : T ⟶ X} (ht : t = g ≫ U.ι)

def overFrame : (P t).obj M ≅ unit T :=
  (Scheme.Modules.pullbackCongr ht).app M ≪≫
    (Scheme.Modules.pullbackComp g U.ι).symm.app M ≪≫
      (P g).mapIso (actualOpenFrame_pullbackIso m) ≪≫ unitPullbackIso g

set_option maxHeartbeats 525000 in
-- Apply the open adjunction and factor the scalar through the chosen frame.
theorem over_eval (a : (P t).obj M ⟶ unit T) {V : X.Opens}
    (hV : V ≤ U) (x : Γ(M,V)) :
    ((J t).homEquiv _ _ a).app V x =
      t.app V (actualOpenFrameSections m hV x) *
        T.presheaf.map (homOfLE le_top).op
          (unitCoefficient ((overFrame m g ht).inv ≫ a)) := by
  let E := overFrame m g ht
  let z := E.inv ≫ a
  have H := actualOpenFrame_pullback_adjoint_app U.ι g ht (unitFrameToScheme X M U m).hom
    z V x _ (open_scheme_app m hV x)
  have he : E.hom = (Scheme.Modules.pullbackCongr ht).hom.app M ≫
      (Scheme.Modules.pullbackComp g U.ι).inv.app M ≫
        (P g).map ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app M ≫
          (unitFrameToScheme X M U m).hom) ≫ (unitPullbackIso g).hom := by
    unfold E overFrame
    rw [open_scheme]
    rfl
  have h : ((J t).homEquiv _ _ (E.hom ≫ z)).app V x =
      z.app (t ⁻¹ᵁ V) (t.app V (actualOpenFrameSections m hV x)) := by
    rw [he]
    simp only [Category.assoc]
    exact H
  rw [unitMapValue,show E.hom ≫ z = a from E.hom_inv_id_assoc a] at h
  exact h

end Omega
end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
