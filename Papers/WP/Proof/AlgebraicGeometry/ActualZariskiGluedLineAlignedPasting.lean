import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiGluedLineAlignedCongr

/-! Pasting the two descriptions of an original aligned line pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X Y : Scheme.{0}} {ι κ : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
  (f : Y ⟶ X) (r : κ → ι)
  (P : κ → Y.Opens) (v : ∀ i j, Γ(Y, P i ⊓ P j))

/-- An actual module isomorphism given by corresponding affine charts
and their exact pulled-back transition sections. -/
structure ActualZariskiGluedLineAligned
    (a : (Scheme.Modules.pullback f).obj (actualZariskiGluedLine O u) ≅
      actualZariskiGluedLine P v) : Prop where
  open_eq : ∀ k, f ⁻¹ᵁ O (r k) = P k
  transition_eq : ∀ i j,
    Y.presheaf.map (homOfLE (inf_le_inf (open_eq i).ge (open_eq j).ge)).op
      (actualZariskiGluedLine_restrictTransition O u f (r i) (r j)) = v i j
  hom_eq : a.hom =
    actualZariskiGluedLine_pullbackAlignedHom O u f r P v open_eq transition_eq

private theorem pastedComparison {C : Type*} [Category C]
    {A B D E M : C} (a : A ≅ B) (b : B ≅ D) (c : E ≅ D)
    {s : E ⟶ M} {t : A ⟶ M} {u : D ⟶ M} {v : B ⟶ M}
    (hu : u = c.inv ≫ s) (hv : v = a.inv ≫ t) (h : b.hom ≫ u = v) :
    (a ≪≫ b ≪≫ c.symm).hom ≫ s = t := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← hu, h, hv, Iso.hom_inv_id_assoc]

section Pasting

variable {Y₀ Z : Scheme.{0}} {κ₀ ν : Type}
  (g : Z ⟶ Y) (s : ν → κ)
  (f₀ : Y₀ ⟶ X) (r₀ : κ₀ → ι) (g₀ : Z ⟶ Y₀) (s₀ : ν → κ₀)
  (P₀ : κ₀ → Y₀.Opens) (v₀ : ∀ i j, Γ(Y₀, P₀ i ⊓ P₀ j))
  (Q : ν → Z.Opens) (w : ∀ i j, Γ(Z, Q i ⊓ Q j))
  (e : g₀ ≫ f₀ = g ≫ f) (hr : r₀ ∘ s₀ = r ∘ s)
  {a : (Scheme.Modules.pullback f).obj (actualZariskiGluedLine O u) ≅
    actualZariskiGluedLine P v}
  {b : (Scheme.Modules.pullback g).obj (actualZariskiGluedLine P v) ≅
    actualZariskiGluedLine Q w}
  {a₀ : (Scheme.Modules.pullback f₀).obj (actualZariskiGluedLine O u) ≅
    actualZariskiGluedLine P₀ v₀}
  {b₀ : (Scheme.Modules.pullback g₀).obj (actualZariskiGluedLine P₀ v₀) ≅
    actualZariskiGluedLine Q w}
  (aA : ActualZariskiGluedLineAligned O u f r P v a)
  (bA : ActualZariskiGluedLineAligned P v g s Q w b)
  (aA₀ : ActualZariskiGluedLineAligned O u f₀ r₀ P₀ v₀ a₀)
  (bA₀ : ActualZariskiGluedLineAligned P₀ v₀ g₀ s₀ Q w b₀)

include aA bA aA₀ bA₀ hr
set_option maxHeartbeats 600000 in
-- The actual section equalities enter only the two composite aligned pullback maps.
/-- The composed comparisons of the actual line agree when the two
composite morphisms and their selections of original charts agree. -/
theorem actualZariskiGluedLine_alignedPasting :
    ((Scheme.Modules.pullbackComp g₀ f₀ ≪≫ Scheme.Modules.pullbackCongr e ≪≫
      (Scheme.Modules.pullbackComp g f).symm).app (actualZariskiGluedLine O u)) ≪≫
        (Scheme.Modules.pullback g).mapIso a ≪≫ b =
    (Scheme.Modules.pullback g₀).mapIso a₀ ≪≫ b₀ := by
  let M := actualZariskiGluedLine O u
  let ψ₀ := (Scheme.Modules.pullbackComp g₀ f₀).app M
  let ψ₁ := (Scheme.Modules.pullbackCongr e).app M
  let ψ₂ := (Scheme.Modules.pullbackComp g f).app M
  let h₁ (k : ν) : (g ≫ f) ⁻¹ᵁ O (r (s k)) = Q k :=
    (congrArg (g ⁻¹ᵁ ·) (aA.open_eq (s k))).trans (bA.open_eq k)
  let h₀ (k : ν) : (g₀ ≫ f₀) ⁻¹ᵁ O (r₀ (s₀ k)) = Q k :=
    (congrArg (g₀ ⁻¹ᵁ ·) (aA₀.open_eq (s₀ k))).trans (bA₀.open_eq k)
  let t₁ := alignedCompositeTransition O u f g r s P v Q w
    aA.open_eq aA.transition_eq bA.open_eq bA.transition_eq h₁
  let t₀ := alignedCompositeTransition O u f₀ g₀ r₀ s₀ P₀ v₀ Q w
    aA₀.open_eq aA₀.transition_eq bA₀.open_eq bA₀.transition_eq h₀
  let c₁ := actualZariskiGluedLine_pullbackAlignedHom O u (g ≫ f) (r ∘ s) Q w h₁ t₁
  let c₀ := actualZariskiGluedLine_pullbackAlignedHom O u (g₀ ≫ f₀) (r₀ ∘ s₀) Q w h₀ t₀
  have hc₁ : c₁ = ψ₂.inv ≫ (Scheme.Modules.pullback g).map a.hom ≫ b.hom := by
    rw [aA.hom_eq, bA.hom_eq]
    exact actualZariskiGluedLine_pullbackAlignedHom_comp O u f g r s P v Q w
      aA.open_eq aA.transition_eq bA.open_eq bA.transition_eq h₁ t₁
  have hc₀ : c₀ = ψ₀.inv ≫ (Scheme.Modules.pullback g₀).map a₀.hom ≫ b₀.hom := by
    rw [aA₀.hom_eq, bA₀.hom_eq]
    exact actualZariskiGluedLine_pullbackAlignedHom_comp O u f₀ g₀ r₀ s₀ P₀ v₀ Q w
      aA₀.open_eq aA₀.transition_eq bA₀.open_eq bA₀.transition_eq h₀ t₀
  have h : ψ₁.hom ≫ c₁ = c₀ :=
    actualZariskiGluedLine_pullbackAlignedHom_congr O u e hr Q w h₀ t₀ h₁ t₁
  apply Iso.ext
  exact pastedComparison ψ₀ ψ₁ ψ₂ hc₁ hc₀ h

end Pasting

end WP.AlgebraicGeometry
