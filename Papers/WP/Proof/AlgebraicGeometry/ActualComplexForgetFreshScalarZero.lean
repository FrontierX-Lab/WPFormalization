import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshScalar

/-! Actual vanishing and simple nonvanishing of the canonical derivative on geometric fibres. -/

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


theorem change_zero (hr : 2 < 2 * g + n) {A : Family g (n + 1)} [IsAffine A.base]
    [IsReduced A.base] (s : unit A.base ≅ markedCotangent A.family 0) {T : Scheme.{0}}
    (x : T ⟶ A.base) : (Pbk x).map (change hr s) = 0 ↔ critical (drop hr A) x := by
  rw [change,Functor.map_comp,Functor.map_comp,
    ← cancel_epi ((Pbk x).map ((Scheme.Modules.pullbackId A.base).hom.app (conormal (mark hr A)))),
    comp_zero,← Functor.map_comp_assoc,Iso.hom_inv_id_app,CategoryTheory.Functor.map_id,
    Category.id_comp,
    ← cancel_mono ((Pbk x).map s.hom),zero_comp,Category.assoc,← Functor.map_comp,
    Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.comp_id]
  rfl

variable {hr : 2 < 2 * g + n} {C : StableMarkedCurveFamily k g n}
    [Smooth C.prestable.projection] (B : Lift hr C)
    (s : unit B.A.base ≅ markedCotangent B.A.family 0)
    (r : C.prestable.curve) (h : ⊤ ≤ B.point ⁻¹ᵁ ((atlas C) r).originalOpen)

theorem zero (j : Fin n) (hj : B.point = C.prestable.marks j) : number B s r h = 0 := by
  let _ := separated C
  have ha : (Pbk B.x).map (change hr s) = 0 :=
    (change_zero hr s B.x).mpr (fresh_zero B j hj)
  have hb : derivative B s = 0 := by
    rw [derivative,Omega.value,ha,zero_comp,comp_zero]
  unfold number
  rw [(Omega.read_zero (atlas C) r B.point h (derivative B s)).mpr hb]
  exact map_zero (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom

theorem nonzero (hj : ∀ j, B.point ≠ C.prestable.marks j) : number B s r h ≠ 0 := by
  let _ := separated C
  let _ : IsIso ((Pbk B.x).map (conormalMap (mark hr B.A) (B.A.family.prestable.marks 0)
      (drop hr B.A).c (𝟙 _) (Category.id_comp _).symm)) := fresh_iso B hj
  have hi : IsIso (derivative B s) := by
    rw [derivative,Omega.value,change,Functor.map_comp,Functor.map_comp]
    infer_instance
  exact ((Omega.read_iso (atlas C) r B.point h (derivative B s)).map
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom).ne_zero

theorem number_transition (r' : C.prestable.curve)
    (h' : ⊤ ≤ B.point ⁻¹ᵁ ((atlas C) r').originalOpen)
    (l : ⊤ ≤ B.point ⁻¹ᵁ (((atlas C) r).originalOpen ⊓ ((atlas C) r').originalOpen)) :
    letI := separated C
    number B s r' h' = actualMarkedOpenEvaluation B.point _ l
      (SignedDegree.coefficient (atlas C) inf_le_left inf_le_right) * number B s r h := by
  let _ := separated C
  unfold number
  rw [Omega.transition _ _ _ _ h h' _ l,map_mul (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom]
  rfl

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
