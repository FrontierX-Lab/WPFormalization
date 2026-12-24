import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailSplit
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchAttachmentConormal

/-! Cotangent comparison on both sides of an attached three-marked tail. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Tail

open WP.Geometry.Prestable Clutch.Contract
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

variable {S : Scheme.{0}} {g n : ℕ} {F : StableMarkedCurveFamily S g n}
    {D : StableMarkedCurveFamily S 0 3} {G : StableMarkedCurveFamily S g (n + 1)} {t : Fin n}

variable [IsReduced G.prestable.curve] (H : Split F t D G)

theorem Split.fresh_iso :
    IsIso (conormalMap (G.prestable.marks 0) (D.prestable.marks 0) H.j (𝟙 _)
      (H.fresh.symm.trans (Category.id_comp _).symm)) := by
  let _ := stableMarked_section_isClosedImmersion G 0
  exact attachment_conormal_iso H.meet H.cover _ _ H.fresh.symm
    (D.prestable.disjoint (by decide : (0 : Fin 3) ≠ 2))

theorem Split.here_iso :
    IsIso (conormalMap (G.prestable.marks t.succ) (D.prestable.marks 1) H.j (𝟙 _)
      (H.here.symm.trans (Category.id_comp _).symm)) := by
  let _ := stableMarked_section_isClosedImmersion G t.succ
  exact attachment_conormal_iso H.meet H.cover _ _ H.here.symm
    (D.prestable.disjoint (by decide : (1 : Fin 3) ≠ 2))

theorem Split.away_iso (s : Fin n) (hs : s ≠ t) :
    IsIso (conormalMap (G.prestable.marks s.succ) (F.prestable.marks s) H.i (𝟙 _)
      ((H.away s hs).symm.trans (Category.id_comp _).symm)) := by
  let _ := stableMarked_section_isClosedImmersion G s.succ
  exact attachment_conormal_iso H.meet.flip ((Set.union_comm _ _).trans H.cover) _ _
    (H.away s hs).symm (F.prestable.disjoint hs)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Tail
