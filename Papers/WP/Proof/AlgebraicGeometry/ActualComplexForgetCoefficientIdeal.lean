import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetVerticalComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetAxisCotangent

/-! Vanishing of the regular coefficient against arbitrary scheme-valued tests. -/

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

open WP.Geometry.ModuleHomSheaf.UnitPullback

theorem pullback_zero_iff (f : unit S ⟶ unit S) (x : T ⟶ S) :
    x.appTop (unitCoefficient f) = 0 ↔ (P x).map f = 0 := by
  rw [← unitCoefficient_pullback]
  constructor
  · intro h
    rw [← cancel_mono (unitPullbackIso x).hom,zero_comp,← cancel_epi (unitPullbackIso x).inv,
      comp_zero]
    apply (actualGlobalUnitSectionEquiv _).injective
    rw [actualGlobalUnitSectionEquiv_apply,actualGlobalUnitSectionEquiv_apply]
    simpa [unitCoefficient] using h
  intro h
  rw [h,zero_comp,comp_zero]
  simp [unitCoefficient]

theorem jet_zero (σ : A ⟶ B) (τ : S ⟶ C) (r : unit A ≅ conormal σ)
    (p : C ⟶ B) (b : S ⟶ A) (h : τ ≫ p = b ≫ σ) (s : unit S ≅ conormal τ)
    (x : T ⟶ S) :
    (P x).map (image σ τ r p b h ≫ s.inv) = 0 ↔
      (P x).map (conormalMap σ τ p b h) = 0 := by
  rw [image,Functor.map_comp,Functor.map_comp,← cancel_mono ((P x).map s.inv),zero_comp]
  rw [← cancel_epi ((P x).map (framePullback b r).hom),comp_zero,Category.assoc]

theorem intrinsic_zero (x : T ⟶ S) :
    x.appTop (unitCoefficient (jet D L i r s)) = 0 ↔
      (P (x ≫ L.left)).map (conormalMap (D.old.prestable.marks i)
        (F.prestable.marks i.succ) D.c (𝟙 _) ((D.marks i).trans
          (Category.id_comp _).symm)) = 0 := by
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
  have hp := Fibre.Vertical.post _ _ _ _ _ _ a ha x (right_iso D L i s)
  have hq := Fibre.Vertical.post _ _ _ _ _ _ a ha x
    (stableMarkedCotangent_baseChangeMap_isIso D.old L.left i)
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
  rw [pullback_zero_iff,jet_zero]
  exact hp.trans (hq.symm.trans (Fibre.Vertical.pre _ _ _ _ _ _ _ _ x
    (stableMarkedCotangent_baseChangeMap_isIso F L.left i.succ)))

end Derivative


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
