import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetOpenUnique
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCanonicalSpecialise
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkFibreValue

/-! Frames induced by an invertible inclusion agree at equal points. -/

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

theorem Reads.same {v : T ⟶ X} {F : (P v).obj M ≅ unit T}
    (he : Reads m t E) (hf : Reads m v F) (ht : ⊤ ≤ t ⁻¹ᵁ U)
    (h : t = v) {N : X.Modules} (φ : N ⟶ M)
    [IsIso ((P t).map φ)] [IsIso ((P v).map φ)] :
    asIso ((P t).map φ) ≪≫ E =
      (Scheme.Modules.pullbackCongr h).app N ≪≫ asIso ((P v).map φ) ≪≫ F := by
  subst v
  obtain rfl := he.unique m hf ht
  rw [show (Scheme.Modules.pullbackCongr rfl).app N = Iso.refl ((P t).obj N) from rfl,
    Iso.refl_trans]

end Omega
end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
