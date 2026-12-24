import Papers.WP.Proof.AlgebraicGeometry.ActualSectionExpansionMark
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionFieldComplement

/-! Keep every smooth marking disjoint from the centre of expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace SectionExpansion

variable {S : Scheme.{0}} {g n : ℕ} (D : SectionExpansion S g n)
variable [IsLocallyNoetherian S] [S.IsSeparated]

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.flat
  PointedPrestableFamily.lfp PointedPrestableFamily.connected
attribute [local instance] originalNoeth originalSeparated

omit [IsLocallyNoetherian S] [S.IsSeparated] in
theorem lift_open {X Y : Scheme.{0}} {p : X ⟶ S} (s : S ⟶ X)
    (M : SmoothSectionNeighbourhood p s) (f : Y ⟶ X) (U : X.Opens)
    [IsIso (pullback.snd f U.ι)] (h : Set.range s ⊆ U) :
    ∃ w : S ⟶ Y, w ≫ f = s ∧ Nonempty (SmoothSectionNeighbourhood (f ≫ p) w) := by
  let _ := M.open_j
  let _ := M.smooth
  let a := pullback.fst f U.ι
  let b := pullback.snd f U.ι
  let t := IsOpenImmersion.lift U.ι s (by rw [Scheme.Opens.range_ι]; exact h)
  have ht : t ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
  let u := t ≫ inv b
  have hu : (u ≫ a) ≫ f = s := by
    rw [Category.assoc, show a ≫ f = b ≫ U.ι from pullback.condition, ← Category.assoc,
      show u ≫ b = t by simp [u], ht]
  let l := pullback.fst (b ≫ U.ι) M.j
  let r := pullback.snd (b ≫ U.ι) M.j
  have h₁ : u ≫ b ≫ U.ι = M.sectionLift ≫ M.j := by
    rw [← Category.assoc, show u ≫ b = t by simp [u], ht, M.factor]
  let v := pullback.lift _ _ h₁
  refine ⟨u ≫ a, hu, ⟨{ U := _, j := l ≫ a, sectionLift := v, factor := ?_, smooth := ?_ }⟩⟩
  · rw [← Category.assoc, pullback.lift_fst]
  · rw [Category.assoc, ← Category.assoc a, show a ≫ f = b ≫ U.ι from pullback.condition,
      ← Category.assoc, show l ≫ b ≫ U.ι = r ≫ M.j from pullback.condition, Category.assoc]
    infer_instance

theorem old_lift (i : Fin n) (h : Disjoint (Set.range (D.F.marks i)) (Set.range D.point)) :
    ∃ w : S ⟶ D.src, w ≫ D.down = D.F.marks i ∧
      Nonempty (SmoothSectionNeighbourhood D.projection w) := by
  let U := markingSupportComplement D.point.ker
  let _ : IsIso (pullback.snd D.down U.ι) :=
    actualIdealDualRelativeProj_offSupport_isIso D.point.ker
  apply lift_open _ (D.F.smoothMarks i) D.down U
  intro x hx
  change x ∉ (D.point.ker.support : Set D.F.curve)
  rw [Scheme.Hom.support_ker, D.point.isClosedEmbedding.isClosed_range.closure_eq]
  exact Set.disjoint_left.mp h hx

end SectionExpansion

end WP.AlgebraicGeometry.MarkedCurves
