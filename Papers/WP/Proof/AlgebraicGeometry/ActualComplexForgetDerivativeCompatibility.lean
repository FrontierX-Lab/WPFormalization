import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeMatrix
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeJet

/-! The conormal derivative transforms as a section of the quotient of marked lines. -/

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

set_option maxHeartbeats 2000000 in
-- Compare four frame maps in the common conormal of the test-curve section.
theorem compatible
    (a : v ≫ L.left = u ≫ I.left) (b : w ≫ R.left = u ≫ I.right)
    (c : z ≫ M.left = v ≫ L.right) (d : z ≫ M.right = w ≫ R.right)
    (τ : T ⟶ U) (π : U ⟶ T) (hπ : τ ≫ π = 𝟙 _)
    (f : U ⟶ I.curve) (l : U ⟶ L.curve) (p : U ⟶ R.curve) (t : U ⟶ M.curve)
    (hf : τ ≫ f = u ≫ I.marks i.succ) (ht : τ ≫ t = z ≫ M.marks i)
    (hl : l ≫ L.projection = π ≫ v) (hp : p ≫ R.projection = π ≫ w)
    (h₁ : l ≫ L.toLeft = (f ≫ I.toLeft) ≫ J.c)
    (h₂ : p ≫ R.toLeft = (f ≫ I.toRight) ≫ H.c)
    (h₃ : t ≫ M.toLeft = l ≫ L.toRight) (h₄ : t ≫ M.toRight = p ≫ R.toRight)
    (m : Mono (image _ τ s (f ≫ I.toRight) (u ≫ I.right)
      (by rw [← Category.assoc, hf, Category.assoc, I.rightMarks, Category.assoc]))) :
    v.appTop (unitCoefficient (jet J L i r r')) *
      u.appTop (markedCotangentTransition I.onCartesianFamilies i.succ r s).val =
    z.appTop (markedCotangentTransition M.onCartesianFamilies i r' s').val *
      w.appTop (unitCoefficient (jet H R i s s')) := by
  have hA : τ ≫ f ≫ I.toLeft = (u ≫ I.left) ≫ F.prestable.marks i.succ := by
    rw [← Category.assoc,hf,Category.assoc,I.leftMarks,Category.assoc]
  have hB : τ ≫ f ≫ I.toRight = (u ≫ I.right) ≫ G.prestable.marks i.succ := by
    rw [← Category.assoc,hf,Category.assoc,I.rightMarks,Category.assoc]
  have hC : τ ≫ l ≫ L.toRight = (v ≫ L.right) ≫ F'.prestable.marks i := by
    rw [← h₃,← Category.assoc,ht,Category.assoc,M.leftMarks,← Category.assoc,c]
  have hD : τ ≫ p ≫ R.toRight = (w ≫ R.right) ≫ G'.prestable.marks i := by
    rw [← h₄,← Category.assoc,ht,Category.assoc,M.rightMarks,← Category.assoc,d]
  have H₁ := matrix_law I i.succ r s τ f u hf _ _ hA _ _ hB rfl rfl rfl rfl
  have H₂ := matrix_law M i r' s' τ t z ht _ _ hC _ _ hD h₃ c h₄ d
  have H₃ := jet_law J L i r r' τ v π hπ _ _ hA l _ hC h₁ a hl rfl
  have H₄ := jet_law H R i s s' τ w π hπ _ _ hB p _ hD h₂ b hp rfl
  have H₅ := rectangle _ _ _ _ _ _ _ _ H₁ H₂ H₃ H₄
  rw [scalar_value,scalar_value,scalar_value,scalar_value,matrix_value,matrix_value] at H₅
  exact H₅

end Derivative


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
