import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetOpenReads
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCanonicalSpecialise
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkFibreValue

/-! Restriction to scalars on any common open in the target. -/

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

theorem Reads.eval (he : Reads m t E)
    (a : (P t).obj M ⟶ unit T) {V : X.Opens} (hV : V ≤ U) (x : Γ(M,V)) :
    ((J t).homEquiv _ _ a).app V x =
      t.app V (actualOpenFrameSections m hV x) *
        T.presheaf.map (homOfLE le_top).op (unitCoefficient (E.inv ≫ a)) := by
  let z := E.inv ≫ a
  have H : ((J t).homEquiv _ _ (E.hom ≫ z)).app V x =
      z.app (t ⁻¹ᵁ V) (t.app V (actualOpenFrameSections m hV x)) := by
    rw [CategoryTheory.Adjunction.homEquiv_naturality_right,Scheme.Modules.Hom.comp_app]
    change z.app (t ⁻¹ᵁ V) (((J t).homEquiv _ _ E.hom).app V x) = _
    rw [he hV x]
  rw [unitMapValue,show E.hom ≫ z = a from E.hom_inv_id_assoc a] at H
  exact H

theorem Reads.top (he : Reads m t E) (a : (P t).obj M ⟶ unit T)
    {V : X.Opens} (hV : V ≤ U) (hT : ⊤ ≤ t ⁻¹ᵁ V) (x : Γ(M,V)) :
    T.presheaf.map (homOfLE hT).op (((J t).homEquiv _ _ a).app V x) =
      t.appLE V ⊤ hT (actualOpenFrameSections m hV x) * unitCoefficient (E.inv ≫ a) := by
  rw [he.eval m a hV x,map_mul,← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (f := T.presheaf.map _),← Functor.map_comp]
  change _ * T.presheaf.map (𝟙 (op (⊤ : T.Opens))) _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

end Omega
end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
