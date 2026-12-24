import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopAway
import Papers.WP.Proof.AlgebraicGeometry.TwoOpenPushoutOverlap
import Papers.WP.Proof.AlgebraicGeometry.StableOpenCoverLocalProperties

/-! Descent of an arbitrary pair of compatible maps on two open charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {A B X Y Z P T I : Scheme.{0}}

variable (u : A ⟶ X) (v : B ⟶ X) [IsOpenImmersion u] [IsOpenImmersion v]
    (h : Set.range u ∪ Set.range v = Set.univ)

def cover (h : Set.range u ∪ Set.range v = Set.univ) : X.OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun b => if b then B else A)
    (fun b => match b with | false => u | true => v) (by
      intro x
      have hx : x ∈ Set.range u ∪ Set.range v := h.symm.le (Set.mem_univ x)
      rcases hx with ha | hb
      · exact ⟨false,ha⟩
      exact ⟨true,hb⟩) (by intro b; cases b <;> assumption)

include h in
theorem ext {f g : X ⟶ Z} (hu : u ≫ f = u ≫ g) (hv : v ≫ f = v ≫ g) : f = g := by
  apply (cover u v h).hom_ext
  intro b
  cases b
  · exact hu
  exact hv

private theorem agree {u : A ⟶ X} {v : B ⟶ X}
    {l : I ⟶ A} {r : I ⟶ B} (H : IsPullback l r u v)
    (a : A ⟶ Y) (b : B ⟶ Y) (he : l ≫ a = r ≫ b)
    (c : T ⟶ A) (d : T ⟶ B) (hc : c ≫ u = d ≫ v) : c ≫ a = d ≫ b := by
  have ht := congrArg (H.lift c d hc ≫ ·) he
  rwa [← Category.assoc,← Category.assoc (H.lift _ _ _),H.lift_fst,H.lift_snd] at ht

include h in
theorem glue {l : I ⟶ A} {r : I ⟶ B} (H : IsPullback l r u v)
    (a : A ⟶ Y) (b : B ⟶ Y) (he : l ≫ a = r ≫ b) :
    ∃ m : X ⟶ Y, u ≫ m = a ∧ v ≫ m = b := by
  let C := cover u v h
  let f : ∀ i : C.I₀, C.X i ⟶ Y
    | false => a
    | true => b
  have hf : ∀ i j, pullback.fst (C.f i) (C.f j) ≫ f i = pullback.snd _ _ ≫ f j := by
    intro i j
    cases i <;> cases j
    · exact congrArg (· ≫ _) ((cancel_mono _).mp pullback.condition)
    · exact agree H a b he _ _ pullback.condition
    · exact (agree H a b he _ _ pullback.condition.symm).symm
    · exact congrArg (· ≫ _) ((cancel_mono _).mp pullback.condition)
  exact ⟨C.glueMorphisms f hf,C.ι_glueMorphisms f hf false,C.ι_glueMorphisms f hf true⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
