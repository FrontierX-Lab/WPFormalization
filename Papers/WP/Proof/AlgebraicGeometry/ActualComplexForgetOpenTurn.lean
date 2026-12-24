import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetOpenRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCanonicalSpecialise
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkFibreValue

/-! Evaluate transition units using the original source and target open frames. -/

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
variable {X : Scheme.{0}} {M : X.Modules} {I : Type} (O : I → X.Opens)
    (e : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    {t : k ⟶ X} {i j : I} {E F : (Scheme.Modules.pullback t).obj M ≅ unit k}

local notation "α" => Scheme.ΓSpecIso (CommRingCat.of ℂ)

theorem transition_value (he : Reads (e i) t E) (hf : Reads (e j) t F)
    (ht : ⊤ ≤ t ⁻¹ᵁ (O i ⊓ O j)) :
    (α).hom (unitCoefficient (F.inv ≫ E.hom)) =
      actualMarkedOpenEvaluation t _ ht (actualOpenFrameTransition O e i j) := by
  let V := O i ⊓ O j
  have hi : V ≤ O i := inf_le_left
  have hj : V ≤ O j := inf_le_right
  have h := hf.image (e j) (e i) he (𝟙 M) hj hi ht
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at h
  rw [h]
  change (α).hom (t.appLE V ⊤ ht (actualOpenFrameSections (e i) hi
    ((actualOpenFrameSections (e j) hj).symm 1))) = _
  rw [actualOpenFrameTransition_sections O e hi hj,LinearEquiv.apply_symm_apply,mul_one]
  change (α).hom (t.appLE V ⊤ ht (X.presheaf.map (𝟙 (op V)) _)) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

end Omega
end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
