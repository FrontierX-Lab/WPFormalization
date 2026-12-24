import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeScalar

/-! Transport of a frame relation to a marked test curve, including non-Cartesian tests. -/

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


variable {α : A ⟶ k} {β : B ⟶ k}
    {F : StableMarkedCurveFamily A g n} {G : StableMarkedCurveFamily B g n}
    (L : MarkedChartSpan α β F G S) (i : Fin n)
    (r : unit A ≅ markedCotangent F i) (s : unit B ≅ markedCotangent G i)

def matrix : unit S ⟶ unit S :=
  (inducedFrame F L.left i r ≪≫ stableMarkedCotangent_iso L.onCartesianFamilies i).hom ≫
    (inducedFrame G L.right i s).inv

theorem matrix_value : unitCoefficient (matrix L i r s) =
    (markedCotangentTransition L.onCartesianFamilies i r s).val := by
  rw [transition_induced]
  rfl

set_option maxHeartbeats 1000000 in
-- Identify the comparison built using both Cartesian isomorphisms on the given span.
theorem matrix_law (τ : T ⟶ U) (f : U ⟶ L.curve) (w : T ⟶ S)
    (hf : τ ≫ f = w ≫ L.marks i)
    (p : U ⟶ F.prestable.curve) (a : T ⟶ A) (hp : τ ≫ p = a ≫ F.prestable.marks i)
    (q : U ⟶ G.prestable.curve) (b : T ⟶ B) (hq : τ ≫ q = b ≫ G.prestable.marks i)
    (h₁ : f ≫ L.toLeft = p) (h₂ : w ≫ L.left = a)
    (h₃ : f ≫ L.toRight = q) (h₄ : w ≫ L.right = b) :
    scalar w (matrix L i r s) ≫ image _ τ s q b hq = image _ τ r p a hp := by
  let η := (cartesianStableFamily G L.right).prestable.marks i
  let l := L.onCartesianFamilies.iso.inv ≫ pullback.fst F.prestable.projection L.left
  have hl : η ≫ l = L.left ≫ F.prestable.marks i := by
    unfold l
    rw [← Category.assoc, show _ ≫ L.onCartesianFamilies.iso.inv = _ from
      L.onCartesianFamilies.symm.marks i]
    exact cartesianMarks_fst _ _ _ F.prestable.section_eq i
  have ht : L.marks i ≫ L.rightCart.isoPullback.hom = η := by
    apply pullback.hom_ext
    · rw [Category.assoc,L.rightCart.isoPullback_hom_fst,L.rightMarks]
      exact (cartesianMarks_fst _ _ _ G.prestable.section_eq i).symm
    rw [Category.assoc,L.rightCart.isoPullback_hom_snd,L.section_eq]
    exact (cartesianMarks_snd _ _ _ G.prestable.section_eq i).symm
  have hu : τ ≫ f ≫ L.rightCart.isoPullback.hom = w ≫ η := by
    rw [← Category.assoc,hf,Category.assoc,ht]
  have hz : (f ≫ L.rightCart.isoPullback.hom) ≫ l = p := by
    change _ ≫ (L.rightCart.isoPullback.inv ≫ L.leftCart.isoPullback.hom) ≫ _ = _
    rw [Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
      L.leftCart.isoPullback_hom_fst,h₁]
  unfold matrix
  rw [induced_action]
  exact square _ _ η τ r s l _ hl (pullback.fst _ _)
    _ (cartesianMarks_fst _ _ _ G.prestable.section_eq i) _ w hu p a hp q b hq
    (inducedFrame G L.right i s) rfl hz h₂
    (by rw [Category.assoc,L.rightCart.isoPullback_hom_fst,h₃]) h₄

end Derivative


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
