import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshTest

/-! Detection of intersections by the conormal of the contracted fresh marking. -/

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

theorem fresh_zero (i : Fin n) (h : B.point = F.prestable.marks i) :
    critical (drop hr B.A) B.x := by
  let d := drop hr B.A
  have hx := (B.point_eq_iff i).mp h
  obtain ⟨j,u,v,H,hu,hv,_,ha,hb⟩ := collision_line B.A hr i B.x hx
  obtain ⟨l,hl,hj,hπ⟩ := d.line_fibre i B.x j H
  have hm := line_fibre_mark B.A.family B.x l hπ 0 u hu (by rw [hj]; exact ha)
  have hn := line_fibre_mark B.A.family B.x l hπ i.succ v hv (by rw [hj]; exact hb)
  have hne := line_mark_nondegenerate B.source l i u v hm hn (IsLocalRing.closedPoint ℂ)
  have hi := line_mark_conormal B.A.family 0 B.x j u ha l hj hne hm
  let π := WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism ℂ
  have he : j ≫ d.c = (π ≫ B.x) ≫ B.A.family.prestable.marks 0 ≫ d.c := by
    rw [Category.assoc,show B.x ≫ _ = _ from hx]
    exact H.w
  exact conormal_constant_bottom _ _ u d.c j B.x _ ha hi (π ≫ B.x) he

theorem previous_iso :
    IsIso (conormalMap (B.A.family.prestable.marks 0 ≫ (drop hr B.A).c) B.point
      B.previous B.x B.marked_square.w) := by
  let d := drop hr B.A
  let _ := d.old.prestable.proper
  let _ := F.prestable.proper
  let _ : IsClosedImmersion B.point := by
    have : IsClosedImmersion (B.point ≫ F.prestable.projection) := by
      rw [B.section_eq]
      infer_instance
    exact IsClosedImmersion.of_comp _ F.prestable.projection
  have hm : (B.A.family.prestable.marks 0 ≫ d.c) ≫ d.old.prestable.projection = 𝟙 _ := by
    rw [Category.assoc,d.over_base,B.A.family.prestable.section_eq]
  let _ : IsClosedImmersion (B.A.family.prestable.marks 0 ≫ d.c) := by
    have : IsClosedImmersion ((B.A.family.prestable.marks 0 ≫ d.c) ≫
        d.old.prestable.projection) := by rw [hm]; infer_instance
    exact IsClosedImmersion.of_comp _ d.old.prestable.projection
  have H := FreshMark.ofMarkedIso (F := d.old) (b := B.x) B.toOld.symm
  exact local_iso d.old.prestable.projection F.prestable.projection _ _ _ _ hm B.section_eq
    H.1 B.marked_square.w

theorem fresh_iso [Smooth F.prestable.projection] (h : ∀ t, B.point ≠ F.prestable.marks t) :
    IsIso ((Scheme.Modules.pullback B.x).map
      (conormalMap (B.A.family.prestable.marks 0 ≫ (drop hr B.A).c)
        (B.A.family.prestable.marks 0) (drop hr B.A).c (𝟙 _) (Category.id_comp _).symm)) := by
  let d := drop hr B.A
  have he := B.unchanged h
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
