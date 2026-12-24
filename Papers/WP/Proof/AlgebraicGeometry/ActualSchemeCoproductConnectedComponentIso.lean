import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Original isomorphisms of coproducts of connected schemes restrict to
isomorphisms of their actual summands. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem factors_connected_into_scheme_coproduct {J : Type} {W : Scheme.{0}}
    [ConnectedSpace W] (C : J → Scheme.{0}) (f : W ⟶ ∐ C) :
    ∃ j, ∃ b : W ⟶ C j, b ≫ Sigma.ι C j = f := by
  let _ : TopologicalSpace J := ⊥
  let : DiscreteTopology J := ⟨rfl⟩
  let pi : (∐ C : Scheme.{0}) → J := fun x => ((sigmaMk C).symm x).1
  have hc : Continuous (fun x : Σ i, C i => x.1) :=
    continuous_sigma fun _ => continuous_const
  have hpi : Continuous pi := hc.comp (sigmaMk C).symm.continuous
  let w : W := Classical.choice inferInstance
  let j := pi (f w)
  have hConst (x : W) : pi (f x) = j :=
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace W) (hpi.comp f.continuous)
      (x := x) (y := w)
  have hRange : Set.range f ⊆ Set.range (Sigma.ι C j) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨⟨k, y⟩, hy⟩ := (sigmaMk C).surjective (f x)
    rw [sigmaMk_mk] at hy
    have hRead : pi (Sigma.ι C k y) = k := by
      change ((sigmaMk C).symm (Sigma.ι C k y)).1 = k
      rw [← sigmaMk_mk, Homeomorph.symm_apply_apply]
    have hEq : k = j := hRead.symm.trans ((congrArg pi hy).trans (hConst x))
    subst k
    exact ⟨y, hy⟩
  exact ⟨j, IsOpenImmersion.lift _ _ hRange, IsOpenImmersion.lift_fac _ _ hRange⟩

/-- The original coproduct isomorphism restricts on each actual connected
summand, with the restriction commuting with the original inclusion. -/
theorem exists_actualSchemeCoproduct_componentIso
    {I J : Type} (C : I → Scheme.{0}) (D : J → Scheme.{0})
    [∀ i, ConnectedSpace (C i)] [∀ j, ConnectedSpace (D j)]
    (e : (∐ C) ≅ ∐ D) (i : I) :
    ∃ j, ∃ f : C i ≅ D j, f.hom ≫ Sigma.ι D j = Sigma.ι C i ≫ e.hom := by
  obtain ⟨j, u, hu⟩ := factors_connected_into_scheme_coproduct D (Sigma.ι C i ≫ e.hom)
  obtain ⟨k, v, hv⟩ := factors_connected_into_scheme_coproduct C (Sigma.ι D j ≫ e.inv)
  have h₁ : (u ≫ v) ≫ Sigma.ι C k = Sigma.ι C i := by
    rw [Category.assoc, hv, ← Category.assoc, hu, Category.assoc, e.hom_inv_id, Category.comp_id]
  let x : C i := Classical.choice inferInstance
  have hIndex : k = i := by
    have h := congrArg (fun a : C i ⟶ ∐ C => a x) h₁
    change Sigma.ι C k ((u ≫ v) x) = Sigma.ι C i x at h
    have h' : sigmaMk C ⟨k, (u ≫ v) x⟩ = sigmaMk C ⟨i, x⟩ := by
      simpa only [sigmaMk_mk] using h
    exact congrArg (fun z : Σ i, C i => z.1) ((sigmaMk C).injective h')
  subst k
  have h₂ : (v ≫ u) ≫ Sigma.ι D j = Sigma.ι D j := by
    rw [Category.assoc, hu, ← Category.assoc, hv, Category.assoc, e.inv_hom_id, Category.comp_id]
  exact ⟨j, {
    hom := u
    inv := v
    hom_inv_id := (cancel_mono (Sigma.ι C i)).mp (h₁.trans (Category.id_comp _).symm)
    inv_hom_id := (cancel_mono (Sigma.ι D j)).mp (h₂.trans (Category.id_comp _).symm) }, hu⟩

end WP.AlgebraicGeometry.MarkedCurves
