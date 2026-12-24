import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineUnitGluing

/-! Identity and composition of the actual inverse-image comparison
of a module glued by Zariski transition sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

private theorem homEquiv_comp_conjugate {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂) (α : L₂ ⟶ L₁)
    {M : C} {N : D} (t : L₁.obj M ⟶ N) :
    b.homEquiv M N (α.app M ≫ t) =
      a.homEquiv M N t ≫ (conjugateEquiv a b α).app N := by
  simp only [Adjunction.homEquiv_unit]
  rw [Functor.map_comp, ← Category.assoc, ← unit_conjugateEquiv, Category.assoc,
    ← (conjugateEquiv a b α).naturality t, Category.assoc]

variable {X Y Z : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
  (u : ∀ i j, Γ(X, O i ⊓ O j)) (f : Y ⟶ X) (g : Z ⟶ Y)

private theorem pullbackAdjoint_comp :
    actualZariskiGluedLine_pullbackAdjoint O u (g ≫ f) =
      actualZariskiGluedLine_pullbackAdjoint O u f ≫
        (Scheme.Modules.pushforward f).map
          (actualZariskiGluedLine_pullbackAdjoint (fun i => f ⁻¹ᵁ O i)
            (actualZariskiGluedLine_restrictTransition O u f) g) ≫
        (Scheme.Modules.pushforwardComp g f).hom.app _ := by
  apply Scheme.Modules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro a
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app, ConcreteCategory.comp_apply]
  rfl

/-- Pulling back the given Zariski transition sections twice yields the
same comparison as pulling them back along the composite morphism. -/
theorem actualZariskiGluedLine_pullbackHom_comp :
    actualZariskiGluedLine_pullbackHom O u (g ≫ f) =
      (Scheme.Modules.pullbackComp g f).inv.app (actualZariskiGluedLine O u) ≫
        (Scheme.Modules.pullback g).map (actualZariskiGluedLine_pullbackHom O u f) ≫
        actualZariskiGluedLine_pullbackHom (fun i => f ⁻¹ᵁ O i)
          (actualZariskiGluedLine_restrictTransition O u f) g := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  let b := Scheme.Modules.pullbackPushforwardAdjunction g
  let c := Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)
  let P := fun i => f ⁻¹ᵁ O i
  let v := actualZariskiGluedLine_restrictTransition O u f
  let M := actualZariskiGluedLine O u
  let N := actualZariskiGluedLine (fun i => g ⁻¹ᵁ P i)
    (actualZariskiGluedLine_restrictTransition P v g)
  let d := actualZariskiGluedLine_pullbackHom O u (g ≫ f)
  let h := actualZariskiGluedLine_pullbackHom O u f
  let k := actualZariskiGluedLine_pullbackHom P v g
  change d = (Scheme.Modules.pullbackComp g f).inv.app M ≫
    (Scheme.Modules.pullback g).map h ≫ k
  apply (c.homEquiv M N).injective
  rw [homEquiv_comp_conjugate (a.comp b) c, Scheme.Modules.conjugateEquiv_pullbackComp_inv]
  change c.homEquiv M N d = a.homEquiv M _
    (b.homEquiv _ N ((Scheme.Modules.pullback g).map h ≫ k)) ≫
      (Scheme.Modules.pushforwardComp g f).hom.app N
  rw [b.homEquiv_naturality_left, a.homEquiv_naturality_right]
  let M₁ := actualZariskiGluedLine P v
  change c.homEquiv M N
      ((c.homEquiv M N).symm (actualZariskiGluedLine_pullbackAdjoint O u (g ≫ f))) =
    a.homEquiv M M₁ ((a.homEquiv M M₁).symm (actualZariskiGluedLine_pullbackAdjoint O u f)) ≫
      (Scheme.Modules.pushforward f).map (b.homEquiv M₁ N
        ((b.homEquiv M₁ N).symm (actualZariskiGluedLine_pullbackAdjoint P v g))) ≫
      (Scheme.Modules.pushforwardComp g f).hom.app N
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact pullbackAdjoint_comp O u f g

/-- The identity morphism induces the actual identity inverse-image comparison. -/
theorem actualZariskiGluedLine_pullbackHom_id :
    actualZariskiGluedLine_pullbackHom O u (𝟙 X) =
      (Scheme.Modules.pullbackId X).hom.app (actualZariskiGluedLine O u) := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)
  let M := actualZariskiGluedLine O u
  apply (a.homEquiv _ _).injective
  have h := homEquiv_comp_conjugate (Adjunction.id (C := X.Modules)) a
    (Scheme.Modules.pullbackId X).hom (𝟙 M)
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
  change a.homEquiv M M ((Scheme.Modules.pullbackId X).hom.app M ≫ 𝟙 M) =
    𝟙 M ≫ (Scheme.Modules.pushforwardId X).inv.app M at h
  have h' : a.homEquiv M M ((Scheme.Modules.pullbackId X).hom.app M) =
      (Scheme.Modules.pushforwardId X).inv.app M :=
    (congrArg (a.homEquiv M M) (Category.comp_id _).symm).trans
      (h.trans (Category.id_comp _))
  change a.homEquiv M M ((a.homEquiv M M).symm (actualZariskiGluedLine_pullbackAdjoint O u (𝟙 X))) =
    a.homEquiv M M ((Scheme.Modules.pullbackId X).hom.app M)
  rw [Equiv.apply_symm_apply, h']
  apply Scheme.Modules.hom_ext
  intro V
  rw [Scheme.Modules.pushforwardId_inv_app_app]
  apply ConcreteCategory.hom_ext
  intro a
  rfl

end WP.AlgebraicGeometry
