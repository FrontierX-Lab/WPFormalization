import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativePost

/-! Invertibility of the chart derivative is intrinsic to the original contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Derivative

variable {A B C D S T U V W X : Scheme.{0}}

open Clutch.Contract
variable {α : A ⟶ k} {β : B ⟶ k}
    {F : StableMarkedCurveFamily A g (n + 1)} {G : StableMarkedCurveFamily B g n}
    (D : Drop F) (L : MarkedChartSpan α β D.old G S) (i : Fin n)
    (r : unit A ≅ markedCotangent F i.succ) (s : unit B ≅ markedCotangent G i)


local notation "P" => Scheme.Modules.pullback

theorem align {σ : A ⟶ C} {τ : S ⟶ U} {p q : U ⟶ C} {b : S ⟶ A}
    (hp : p = q) (h : τ ≫ p = b ≫ σ) :
    conormalMap σ τ p b h =
      conormalMap σ τ q b ((congrArg (τ ≫ ·) hp.symm).trans h) := by
  subst p
  rfl

include s in
theorem right_iso :
    IsIso (conormalMap (G.prestable.marks i)
      ((cartesianStableFamily D.old L.left).prestable.marks i)
        (L.leftCart.isoPullback.inv ≫ L.toRight) L.right (by
          rw [← Category.assoc]
          have hm : (cartesianStableFamily D.old L.left).prestable.marks i ≫
              L.leftCart.isoPullback.inv = L.marks i := by
            apply L.leftCart.hom_ext
            · rw [Category.assoc, L.leftCart.isoPullback_inv_fst, L.leftMarks]
              exact cartesianMarks_fst _ _ _ D.old.prestable.section_eq i
            rw [Category.assoc, L.leftCart.isoPullback_inv_snd, L.section_eq]
            exact cartesianMarks_snd _ _ _ D.old.prestable.section_eq i
          rw [hm, L.rightMarks])) := by
  let e := L.onCartesianFamilies.symm
  have h := induced_action e i s
  have he : e.iso.inv ≫ pullback.fst G.prestable.projection L.right =
      L.leftCart.isoPullback.inv ≫ L.toRight := by
    change (L.leftCart.isoPullback.inv ≫ L.rightCart.isoPullback.hom) ≫ _ = _
    rw [Category.assoc,L.rightCart.isoPullback_hom_fst]
  rw [align he] at h
  apply image_iso _ _ s
  unfold image
  rw [← h]
  infer_instance

set_option maxHeartbeats 1800000 in
-- Compare the two original conormal squares over the left and right chart maps.
theorem intrinsic (x : T ⟶ S) :
    IsIso ((P x).map (jet D L i r s)) ↔
      IsIso ((P (x ≫ L.left)).map (conormalMap (D.old.prestable.marks i)
        (F.prestable.marks i.succ) D.c (𝟙 _) ((D.marks i).trans (Category.id_comp _).symm))) := by
  let σ := (cartesianStableFamily D.old L.left).prestable.marks i
  let τ := (cartesianStableFamily F L.left).prestable.marks i.succ
  let a := graph D L ≫ L.leftCart.isoPullback.hom
  have ha : τ ≫ a = 𝟙 _ ≫ σ := by
    unfold a τ
    rw [← Category.assoc,graph_mark,Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc,L.leftCart.isoPullback_hom_fst,L.leftMarks]
      exact (cartesianMarks_fst _ _ _ D.old.prestable.section_eq i).symm
    rw [Category.assoc,L.leftCart.isoPullback_hom_snd,L.section_eq]
    exact (cartesianMarks_snd _ _ _ D.old.prestable.section_eq i).symm
  have hp := post _ _ _ _ _ _ a ha x (right_iso D L i s)
  have hq := post _ _ _ _ _ _ a ha x (stableMarkedCotangent_baseChangeMap_isIso D.old L.left i)
  have he : a ≫ L.leftCart.isoPullback.inv ≫ L.toRight = graph D L ≫ L.toRight := by
    unfold a
    rw [Category.assoc,Iso.hom_inv_id_assoc]
  have hf : a ≫ pullback.fst D.old.prestable.projection L.left =
      pullback.fst F.prestable.projection L.left ≫ D.c := by
    unfold a
    rw [Category.assoc,L.leftCart.isoPullback_hom_fst,graph_left]
  rw [align he] at hp
  rw [align hf] at hq
  unfold jet
  rw [jet_iso]
  exact hp.trans (hq.symm.trans (pre _ _ _ _ _ _ _ _ x
    (stableMarkedCotangent_baseChangeMap_isIso F L.left i.succ)))

end Derivative


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
