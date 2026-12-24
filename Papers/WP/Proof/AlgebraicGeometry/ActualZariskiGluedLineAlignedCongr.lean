import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiGluedLineSubcoverNaturality

/-! Congruence of the actual aligned pullback map under the equality of
the morphisms and the selected original charts. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X Y : Scheme.{0}} {ι κ : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
  {f g : Y ⟶ X} (e : f = g) {r s : κ → ι} (hr : r = s)
  (P : κ → Y.Opens) (v : ∀ i j, Γ(Y, P i ⊓ P j))
  (hF : ∀ k, f ⁻¹ᵁ O (r k) = P k)
  (uF : ∀ i j, Y.presheaf.map (homOfLE (inf_le_inf (hF i).ge (hF j).ge)).op
    (actualZariskiGluedLine_restrictTransition O u f (r i) (r j)) = v i j)
  (hG : ∀ k, g ⁻¹ᵁ O (s k) = P k)
  (uG : ∀ i j, Y.presheaf.map (homOfLE (inf_le_inf (hG i).ge (hG j).ge)).op
    (actualZariskiGluedLine_restrictTransition O u g (s i) (s j)) = v i j)

include hr in
/-- Changing the written form of the actual pullback morphism and the
selected original charts preserves the same sheaf map. -/
theorem actualZariskiGluedLine_pullbackAlignedHom_congr :
    (Scheme.Modules.pullbackCongr e).hom.app (actualZariskiGluedLine O u) ≫
        actualZariskiGluedLine_pullbackAlignedHom O u g s P v hG uG =
      actualZariskiGluedLine_pullbackAlignedHom O u f r P v hF uF := by
  subst g
  subst s
  exact Category.id_comp _

section AlignedTransitionComposition

variable {X Y Z : Scheme.{0}} {ι κ ν : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j)) (f : Y ⟶ X) (g : Z ⟶ Y)
  (r : κ → ι) (s : ν → κ)
  (P : κ → Y.Opens) (v : ∀ i j, Γ(Y, P i ⊓ P j))
  (Q : ν → Z.Opens) (w : ∀ i j, Γ(Z, Q i ⊓ Q j))
  (hr : ∀ k, f ⁻¹ᵁ O (r k) = P k)
  (ur : ∀ i j, Y.presheaf.map (homOfLE (inf_le_inf (hr i).ge (hr j).ge)).op
    (actualZariskiGluedLine_restrictTransition O u f (r i) (r j)) = v i j)
  (hs : ∀ l, g ⁻¹ᵁ P (s l) = Q l)
  (us : ∀ i j, Z.presheaf.map (homOfLE (inf_le_inf (hs i).ge (hs j).ge)).op
    (actualZariskiGluedLine_restrictTransition P v g (s i) (s j)) = w i j)
  (hc : ∀ l, (g ≫ f) ⁻¹ᵁ O (r (s l)) = Q l)

include ur us in
/-- Alignment of the actual transition sections is preserved by composing
the pullback maps and their selected charts. -/
theorem alignedCompositeTransition (i j : ν) :
    Z.presheaf.map (homOfLE (inf_le_inf (hc i).ge (hc j).ge)).op
      (actualZariskiGluedLine_restrictTransition O u (g ≫ f) (r (s i)) (r (s j))) = w i j := by
  let V := O (r (s i)) ⊓ O (r (s j))
  let U := P (s i) ⊓ P (s j)
  let W := Q i ⊓ Q j
  let e₁ : U ≤ f ⁻¹ᵁ V := inf_le_inf (hr (s i)).ge (hr (s j)).ge
  let e₂ : W ≤ g ⁻¹ᵁ U := inf_le_inf (hs i).ge (hs j).ge
  let e₃ : W ≤ (g ≫ f) ⁻¹ᵁ V := inf_le_inf (hc i).ge (hc j).ge
  change ((g ≫ f).appLE V W e₃) (u (r (s i)) (r (s j))) = _
  have h : f.appLE V U e₁ ≫ g.appLE U W e₂ = (g ≫ f).appLE V W e₃ :=
    Scheme.Hom.appLE_comp_appLE g f V U W e₁ e₂
  rw [← h]
  change g.appLE U W e₂ (f.appLE V U e₁ (u (r (s i)) (r (s j)))) = _
  have h₁ : f.appLE V U e₁ (u (r (s i)) (r (s j))) = v (s i) (s j) := ur (s i) (s j)
  rw [h₁]
  exact us i j

end AlignedTransitionComposition

end WP.AlgebraicGeometry
