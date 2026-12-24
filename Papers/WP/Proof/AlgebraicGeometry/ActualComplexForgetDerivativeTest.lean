import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeCompatibility

/-! A Cartesian source suffices to test the transformation law of the derivative. -/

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
variable {K : Scheme.{0}} {α : A ⟶ k} {β : B ⟶ k} {γ : C ⟶ k} {δ : D ⟶ k}
    {F : StableMarkedCurveFamily A g (n + 1)} {G : StableMarkedCurveFamily B g (n + 1)}
    {F' : StableMarkedCurveFamily C g n} {G' : StableMarkedCurveFamily D g n}
    (J : Drop F) (H : Drop G)
    (I : MarkedChartSpan α β F G S) (L : MarkedChartSpan α γ J.old F' V)
    (R : MarkedChartSpan β δ H.old G' W) (M : MarkedChartSpan γ δ F' G' X)
    (u : T ⟶ S) (v : T ⟶ V) (w : T ⟶ W) (z : T ⟶ X)
    (i : Fin n)
    (r : unit A ≅ markedCotangent F i.succ) (s : unit B ≅ markedCotangent G i.succ)
    (r' : unit C ≅ markedCotangent F' i) (s' : unit D ≅ markedCotangent G' i)

set_option maxHeartbeats 1800000 in
-- First transport all four frames to the pullback of the right source curve.
theorem test
    (a : v ≫ L.left = u ≫ I.left) (b : w ≫ R.left = u ≫ I.right)
    (c : z ≫ M.left = v ≫ L.right) (d : z ≫ M.right = w ≫ R.right)
    (bridge : ∀ {Z : Scheme.{0}} (f : Z ⟶ I.curve) (π : Z ⟶ T),
      f ≫ I.projection = π ≫ u →
      ∃ (l : Z ⟶ L.curve) (p : Z ⟶ R.curve) (t : Z ⟶ M.curve),
        l ≫ L.projection = π ≫ v ∧ p ≫ R.projection = π ≫ w ∧ t ≫ M.projection = π ≫ z ∧
        l ≫ L.toLeft = (f ≫ I.toLeft) ≫ J.c ∧ p ≫ R.toLeft = (f ≫ I.toRight) ≫ H.c ∧
        t ≫ M.toLeft = l ≫ L.toRight ∧ t ≫ M.toRight = p ≫ R.toRight) :
    v.appTop (unitCoefficient (jet J L i r r')) *
      u.appTop (markedCotangentTransition I.onCartesianFamilies i.succ r s).val =
    z.appTop (markedCotangentTransition M.onCartesianFamilies i r' s').val *
      w.appTop (unitCoefficient (jet H R i s s')) := by
  let q := u ≫ I.right
  let τ := (cartesianStableFamily G q).prestable.marks i.succ
  let π := pullback.snd G.prestable.projection q
  let y := pullback.fst G.prestable.projection q
  have hπ : τ ≫ π = 𝟙 _ := cartesianMarks_snd _ _ _ G.prestable.section_eq i.succ
  have hy : τ ≫ y = q ≫ G.prestable.marks i.succ :=
    cartesianMarks_fst _ _ _ G.prestable.section_eq i.succ
  have h : y ≫ G.prestable.projection = (π ≫ u) ≫ I.right :=
    pullback.condition.trans (Category.assoc _ _ _).symm
  let f := I.rightCart.lift _ _ h
  have hfr : f ≫ I.toRight = y := I.rightCart.lift_fst _ _ _
  have hfp : f ≫ I.projection = π ≫ u := I.rightCart.lift_snd _ _ _
  have hf : τ ≫ f = u ≫ I.marks i.succ := by
    apply I.rightCart.hom_ext
    · rw [Category.assoc,hfr,hy,Category.assoc,Category.assoc,I.rightMarks]
    rw [Category.assoc,hfp,← Category.assoc,hπ,Category.id_comp,Category.assoc,
      I.section_eq,Category.comp_id]
  obtain ⟨l,p,t,hl,hp,ht,h₁,h₂,h₃,h₄⟩ := bridge f π hfp
  have hl' : τ ≫ l = v ≫ L.marks i := by
    apply L.leftCart.hom_ext
    · rw [Category.assoc,h₁,← Category.assoc,← Category.assoc,hf,Category.assoc u,
        I.leftMarks,Category.assoc,Category.assoc,J.marks,Category.assoc v,L.leftMarks,
        ← Category.assoc v,a,Category.assoc]
    rw [Category.assoc,hl,← Category.assoc,hπ,Category.id_comp,Category.assoc,
      L.section_eq,Category.comp_id]
  have ht' : τ ≫ t = z ≫ M.marks i := by
    apply M.leftCart.hom_ext
    · rw [Category.assoc,h₃,← Category.assoc,hl',Category.assoc,L.rightMarks,Category.assoc z,
        M.leftMarks,← Category.assoc z,c,Category.assoc]
    rw [Category.assoc,ht,← Category.assoc,hπ,Category.id_comp,Category.assoc,
      M.section_eq,Category.comp_id]
  apply compatible J H I L R M u v w z i r s r' s' a b c d τ π hπ f l p t hf ht'
    hl hp h₁ h₂ h₃ h₄
  have hi : ∀ (j : (cartesianStableFamily G q).prestable.curve ⟶ G.prestable.curve)
      (hj : τ ≫ j = q ≫ G.prestable.marks i.succ),
      j = y → Mono (image _ τ s j q hj) := by
    rintro _ _ rfl
    change Mono (inducedFrame G q i.succ s).hom
    infer_instance
  exact hi _ _ hfr

end Derivative


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
