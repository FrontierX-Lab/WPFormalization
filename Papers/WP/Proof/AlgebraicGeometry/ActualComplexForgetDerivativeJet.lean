import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchChartDrop

/-! The differential of contraction in the chosen frames of the source and target charts. -/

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

def graph : (cartesianStableFamily F L.left).prestable.curve ⟶ L.curve :=
  L.leftCart.lift (pullback.fst F.prestable.projection L.left ≫ D.c)
    (pullback.snd F.prestable.projection L.left)
    (by rw [Category.assoc,D.over_base,pullback.condition])

theorem graph_left : graph D L ≫ L.toLeft = pullback.fst F.prestable.projection L.left ≫ D.c :=
  L.leftCart.lift_fst _ _ _

theorem graph_base : graph D L ≫ L.projection = pullback.snd F.prestable.projection L.left :=
  L.leftCart.lift_snd _ _ _

theorem graph_mark : (cartesianStableFamily F L.left).prestable.marks i.succ ≫ graph D L =
    L.marks i := by
  apply L.leftCart.hom_ext
  · rw [Category.assoc,graph_left,← Category.assoc, L.leftMarks]
    rw [show (cartesianStableFamily F L.left).prestable.marks i.succ ≫
      pullback.fst F.prestable.projection L.left = _ from
      cartesianMarks_fst _ _ _ F.prestable.section_eq i.succ,Category.assoc,D.marks]
  rw [Category.assoc,graph_base,L.section_eq]
  exact cartesianMarks_snd _ _ _ F.prestable.section_eq i.succ

def jet : unit S ⟶ unit S :=
  image (G.prestable.marks i) ((cartesianStableFamily F L.left).prestable.marks i.succ)
    s (graph D L ≫ L.toRight) L.right (by rw [← Category.assoc, graph_mark, L.rightMarks]) ≫
    (inducedFrame F L.left i.succ r).inv

set_option maxHeartbeats 1000000 in
-- Compare both induced frames after a pullback along an arbitrary test morphism.
theorem jet_law (τ : T ⟶ U) (w : T ⟶ S) (π : U ⟶ T) (hπ : τ ≫ π = 𝟙 _)
    (f : U ⟶ F.prestable.curve) (a : T ⟶ A) (hf : τ ≫ f = a ≫ F.prestable.marks i.succ)
    (l : U ⟶ L.curve) (b : T ⟶ B) (hl : τ ≫ l ≫ L.toRight = b ≫ G.prestable.marks i)
    (h₁ : l ≫ L.toLeft = f ≫ D.c) (h₂ : w ≫ L.left = a)
    (h₃ : l ≫ L.projection = π ≫ w) (h₄ : w ≫ L.right = b) :
    scalar w (jet D L i r s) ≫ image _ τ r f a hf = image _ τ s (l ≫ L.toRight) b hl := by
  have ht : f ≫ F.prestable.projection = (π ≫ w) ≫ L.left := by
    rw [← D.over_base,← Category.assoc,← h₁,Category.assoc,L.leftCart.w,← Category.assoc,h₃]
  let u := pullback.lift _ _ ht
  have hu : τ ≫ u = w ≫ (cartesianStableFamily F L.left).prestable.marks i.succ := by
    apply pullback.hom_ext
    · rw [Category.assoc,show u ≫ _ = _ from pullback.lift_fst _ _ ht,hf,Category.assoc,
        show (cartesianStableFamily F L.left).prestable.marks i.succ ≫
          pullback.fst F.prestable.projection L.left = _ from
          cartesianMarks_fst _ _ _ F.prestable.section_eq i.succ,← Category.assoc,h₂]
    rw [Category.assoc,show u ≫ _ = _ from pullback.lift_snd _ _ ht,← Category.assoc,hπ,
      Category.id_comp,Category.assoc,
      show (cartesianStableFamily F L.left).prestable.marks i.succ ≫
        pullback.snd F.prestable.projection L.left = _ from
        cartesianMarks_snd _ _ _ F.prestable.section_eq i.succ,Category.comp_id]
  have he : u ≫ graph D L = l := by
    apply L.leftCart.hom_ext
    · rw [Category.assoc,graph_left,← Category.assoc,
        show u ≫ _ = _ from pullback.lift_fst _ _ ht,h₁]
    rw [Category.assoc,graph_base,show u ≫ _ = _ from pullback.lift_snd _ _ ht,h₃]
  exact square _ _ _ τ s r (graph D L ≫ L.toRight) L.right
    (by
      rw [← Category.assoc]
      exact (congrArg (· ≫ L.toRight) (graph_mark D L i)).trans (L.rightMarks i))
    (pullback.fst _ _) _
    (cartesianMarks_fst _ _ _ F.prestable.section_eq i.succ) u w hu _ b hl _ a hf
    (inducedFrame F L.left i.succ r) rfl (by rw [← Category.assoc, he]) h₄
    (pullback.lift_fst _ _ ht) h₂

end Derivative


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
