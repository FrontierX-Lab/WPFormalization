import Papers.WP.Proof.AlgebraicGeometry.ActualScalarGluedAtlas

/-! Scalar extension carries a Cartesian pair of morphisms to a Cartesian
pair, using their actual scheme pullbacks and literal comparison maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

universe u

variable {S T : Scheme.{u}} (s : T ⟶ S)

@[simp]
theorem actualScalarChartMap_id {A : Scheme.{u}} (p : A ⟶ S) :
    actualScalarChartMap s p p (𝟙 _) (Category.id_comp _) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

theorem actualScalarChartMap_comp {A B C : Scheme.{u}}
    (p : A ⟶ S) (q : B ⟶ S) (r : C ⟶ S) (f : B ⟶ A) (g : C ⟶ B)
    (hf : f ≫ p = q) (hg : g ≫ q = r) :
    actualScalarChartMap s q r g hg ≫ actualScalarChartMap s p q f hf =
      actualScalarChartMap s p r (g ≫ f) (by rw [Category.assoc, hf, hg]) := by
  apply pullback.hom_ext <;> simp [Category.assoc]

/-- Base change of a Cartesian square over a fixed base scheme is Cartesian. -/
theorem actualScalarPullback_isPullback {A B P X : Scheme.{u}} (p : X ⟶ S)
    (a : A ⟶ S) (b : B ⟶ S) (q : P ⟶ S)
    {f : A ⟶ X} {g : B ⟶ X} {l : P ⟶ A} {r : P ⟶ B} (h : IsPullback l r f g)
    (hf : f ≫ p = a) (hg : g ≫ p = b) (hl : l ≫ a = q) (hr : r ≫ b = q) :
    IsPullback (actualScalarChartMap s a q l hl)
      (actualScalarChartMap s b q r hr) (actualScalarChartMap s p a f hf)
      (actualScalarChartMap s p b g hg) := by
  let l' := actualScalarChartMap s a q l hl
  let r' := actualScalarChartMap s b q r hr
  let f' := actualScalarChartMap s p a f hf
  let g' := actualScalarChartMap s p b g hg
  have L : IsPullback l' (pullback.snd s q) (pullback.snd s a) l :=
    actualScalarChartMap_isPullback s _ _ _ _
  have R : IsPullback (r' ≫ pullback.snd s b) l' g (f' ≫ pullback.snd s p) := by
    rw [show r' ≫ pullback.snd s b = pullback.snd s q ≫ r from
      actualScalarChartMap_snd s _ _ _ _,
      show f' ≫ pullback.snd s p = pullback.snd s a ≫ f from
        actualScalarChartMap_snd s _ _ _ _]
    exact (L.paste_vert h).flip
  have H : r' ≫ g' = l' ≫ f' := by
    change actualScalarChartMap s b q r hr ≫ actualScalarChartMap s p b g hg =
      actualScalarChartMap s a q l hl ≫ actualScalarChartMap s p a f hf
    apply pullback.hom_ext
    · simp
    · simp only [Category.assoc, actualScalarChartMap_snd_assoc, actualScalarChartMap_snd]
      exact congrArg (pullback.snd s q ≫ ·) h.w.symm
  exact (R.of_right H (actualScalarChartMap_isPullback s _ _ _ _).flip).flip

end WP.AlgebraicGeometry.MarkedCurves
