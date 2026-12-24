import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedTransitionSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedSpanCotangentComparison

/-! Scalar calculus for the image of a frame under a possibly vanishing conormal map. -/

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

def scalar (w : T ⟶ S) (a : unit S ⟶ unit S) : unit T ⟶ unit T :=
  (WP.Geometry.GlobalConormal.unitPullbackIso w).inv ≫ (Scheme.Modules.pullback w).map a ≫
    (WP.Geometry.GlobalConormal.unitPullbackIso w).hom

theorem scalar_value (w : T ⟶ S) (a : unit S ⟶ unit S) :
    unitCoefficient (scalar w a) = w.appTop (unitCoefficient a) := unitCoefficient_pull w a

def image (σ : A ⟶ B) (τ : T ⟶ U) (r : unit A ≅ conormal σ)
    (p : U ⟶ B) (b : T ⟶ A) (h : τ ≫ p = b ≫ σ) : unit T ⟶ conormal τ :=
  (framePullback b r).hom ≫ conormalMap σ τ p b h

theorem image_scale {M : S.Modules} {N : T.Modules} (w : T ⟶ S)
    (f : (Scheme.Modules.pullback w).obj M ⟶ N) (a : unit S ⟶ M) (b : unit S ≅ M) :
    scalar w (a ≫ b.inv) ≫ sectionImage w b.hom ≫ f = sectionImage w a ≫ f := by
  simp only [scalar,sectionImage,Functor.map_comp,Category.assoc (obj := T.Modules),
    Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc,← Functor.map_comp_assoc,
    Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem square (σ : A ⟶ B) (δ : C ⟶ D) (η : S ⟶ X) (τ : T ⟶ U)
    (r : unit A ≅ conormal σ) (s : unit C ≅ conormal δ)
    (p : X ⟶ B) (b : S ⟶ A) (hp : η ≫ p = b ≫ σ)
    (q : X ⟶ D) (c : S ⟶ C) (hq : η ≫ q = c ≫ δ)
    (f : U ⟶ X) (w : T ⟶ S) (hf : τ ≫ f = w ≫ η)
    (l : U ⟶ B) (u : T ⟶ A) (hl : τ ≫ l = u ≫ σ)
    (m : U ⟶ D) (v : T ⟶ C) (hm : τ ≫ m = v ≫ δ)
    (a : unit S ≅ conormal η) (ha : a.hom = image δ η s q c hq)
    (h₁ : f ≫ p = l) (h₂ : w ≫ b = u) (h₃ : f ≫ q = m) (h₄ : w ≫ c = v) :
    scalar w (image σ η r p b hp ≫ a.inv) ≫ image δ τ s m v hm =
      image σ τ r l u hl := by
  have h := image_scale w (conormalMap _ _ f w hf) (image σ η r p b hp) a
  rw [ha] at h
  unfold image at *
  rw [paste_frame_eq _ _ _ _ _ hp _ _ hf r h₁ h₂ hl,
    paste_frame_eq _ _ _ _ _ hq _ _ hf s h₃ h₄ hm] at h
  exact h

theorem rectangle {M : T.Modules} (a b c d : unit T ⟶ M) [Mono b]
    (α β γ δ : unit T ⟶ unit T) (hα : α ≫ b = a) (hβ : β ≫ d = c)
    (hγ : γ ≫ a = c) (hδ : δ ≫ b = d) :
    unitCoefficient γ * unitCoefficient α = unitCoefficient β * unitCoefficient δ := by
  rw [← unitCoefficient_comp,← unitCoefficient_comp]
  apply congrArg unitCoefficient
  apply (cancel_mono b).mp
  rw [Category.assoc,hα,hγ,Category.assoc,hδ,hβ]

end Derivative


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
