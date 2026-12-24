import Papers.WP.Proof.External.Classical.ActualClearedSectionLifts

/-! Detection on a dense open survives internal Hom and all twists. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


def Detects (U : W.Opens) (F : W.Modules) : Prop :=
  ∀ V : W.Opens, Function.Injective
    (F.presheaf.map (homOfLE (show V ⊓ U ≤ V from inf_le_left)).op)

theorem Detects.hom (h : Detects U F) (G : W.Modules) :
    Detects U (homSheaf W G F) := by
  intro V x y hxy
  change restrict W G F (show V ⊓ U ≤ V from inf_le_left) x =
    restrict W G F (show V ⊓ U ≤ V from inf_le_left) y at hxy
  change @Eq (G.over V ⟶ F.over V) x y
  ext J w
  let D := J.unop.left ⊓ U
  let k : D ≤ V ⊓ U := inf_le_inf J.unop.hom.le le_rfl
  let B : (Over (V ⊓ U))ᵒᵖ := op (Over.mk (homOfLE k))
  let g : Over.mk (homOfLE (k.trans inf_le_left)) ⟶ J.unop :=
    Over.homMk (homOfLE inf_le_left) (Subsingleton.elim _ _)
  apply h J.unop.left
  refine (PresheafOfModules.naturality_apply x.val g.op w).symm.trans ?_
  refine Eq.trans ?_ (PresheafOfModules.naturality_apply y.val g.op w)
  exact congrArg (fun z : HomSection W G F (V ⊓ U) =>
    z.val.app B ((G.over V).val.map g.op w)) hxy

theorem Detects.twist (h : Detects U F) (P : W.Modules) (n : ℕ) :
    Detects U ((powerStep P n).obj F) := by
  induction n generalizing F with
  | zero => exact h
  | succ n ih => exact ih (h.hom (lineDual P))

theorem Detects.top (h : Detects U F) :
    Function.Injective (F.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) := by
  have hh (B : W.Opens) (he : B = ⊤ ⊓ U) (j : B ⟶ ⊤) :
      Function.Injective (F.presheaf.map j.op) := by
    subst B
    exact h ⊤
  exact hh U (top_inf_eq U).symm _

theorem detects_closed [IsIntegral T] (t : T ⟶ W)
    (hu : Nonempty (t ⁻¹ᵁ U)) : Detects U (directUnit t) := by
  intro V
  let a := t ⁻¹ᵁ V
  let b := t ⁻¹ᵁ U
  let j : t ⁻¹ᵁ (V ⊓ U) ⟶ a := homOfLE (fun _ hx => hx.1)
  change Function.Injective (T.presheaf.map j.op)
  by_cases h : (a : Set T).Nonempty
  · have hd := b.isOpen.dense (Set.nonempty_coe_sort.mp hu)
    obtain ⟨x, hx, hy⟩ := hd.exists_mem_open a.isOpen h
    let _ : Nonempty (t ⁻¹ᵁ (V ⊓ U)) := ⟨⟨x, hy, hx⟩⟩
    exact map_injective_of_isIntegral T j
  · have ha : a = ⊥ := SetLike.ext' (Set.not_nonempty_iff_eq_empty.mp h)
    have hs : Subsingleton Γ(T, a) := by rw [ha]; infer_instance
    exact fun _ _ _ => hs.elim _ _

end GradedSections
end WP.NefFoundations
