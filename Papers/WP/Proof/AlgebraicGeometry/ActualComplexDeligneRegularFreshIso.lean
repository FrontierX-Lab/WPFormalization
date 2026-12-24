import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularUnchanged
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshPoint

/-! The fresh conormal is invertible away from collisions and singular points. -/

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

variable {hr : 2 < 2 * g + n} {F : StableMarkedCurveFamily k g n} (B : Lift hr F)

theorem regular_fresh_iso
    (hreg : SmoothAt F.prestable.projection (B.point (IsLocalRing.closedPoint ℂ)))
    (h : ∀ t, B.point ≠ F.prestable.marks t) :
    IsIso ((Scheme.Modules.pullback B.x).map
      (conormalMap (B.A.family.prestable.marks 0 ≫ (drop hr B.A).c)
        (B.A.family.prestable.marks 0) (drop hr B.A).c (𝟙 _) (Category.id_comp _).symm)) := by
  let d := drop hr B.A
  have he := B.unchanged_regular hreg h
  let _ := F.prestable.proper
  let _ := noetherian B.source
  let _ := previous_iso B
  have hi := open_iso B.point B.section_eq B.contract (B.source.prestable.marks 0) rfl
  have hs : B.source.prestable.marks 0 ≫ B.origin = B.x ≫ B.A.family.prestable.marks 0 :=
    cartesianMarks_fst _ _ _ B.A.family.prestable.section_eq _
  have hj : IsIso (conormalMap (B.A.family.prestable.marks 0)
      (B.source.prestable.marks 0) B.origin B.x hs) :=
    stableMarkedCotangent_baseChangeMap_isIso B.A.family B.x 0
  let f := conormalMap (B.A.family.prestable.marks 0 ≫ d.c)
    (B.A.family.prestable.marks 0) d.c (𝟙 _) (Category.id_comp _).symm
  have hg : IsIso ((Scheme.Modules.pullback B.x).map f ≫
      conormalMap (B.A.family.prestable.marks 0)
        (B.source.prestable.marks 0) B.origin B.x hs) := by
    unfold f
    rw [conormal_comp]
    have hq : IsIso (conormalMap (B.A.family.prestable.marks 0 ≫ d.c)
        (B.source.prestable.marks 0) (B.origin ≫ d.c) (B.x ≫ 𝟙 _)
        (compositeSquare _ _ _ _ _ (Category.id_comp _).symm _ _ hs)) := by
      rw [Derivative.align B.square.w.symm]
      apply conormal_composite_iso _ B.point _ B.previous (B.x ≫ 𝟙 _)
        (by rw [Category.comp_id]; exact B.marked_square.w) B.contract
        (Category.id_comp _).symm _ _ rfl
      · have H (y : k ⟶ B.A.base) (hy : y = B.x)
            (h' : B.point ≫ B.previous = y ≫ B.A.family.prestable.marks 0 ≫ d.c) :
            IsIso (conormalMap (B.A.family.prestable.marks 0 ≫ d.c) B.point B.previous y h') :=
          by subst y; exact previous_iso B
        exact H _ (Category.comp_id _) _
      infer_instance
    infer_instance
  exact IsIso.of_isIso_comp_right _ (conormalMap (B.A.family.prestable.marks 0)
    (B.source.prestable.marks 0) B.origin B.x hs)

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
