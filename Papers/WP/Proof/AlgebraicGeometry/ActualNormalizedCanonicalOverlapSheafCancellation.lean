import Papers.WP.Proof.Geometry.ActualModuleHomPullbackTransport

/-! On an actual affine overlap, the literal conductor coefficient
cancels out of maps of the original associated line modules. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : CommRingCat.{0}}

private theorem tilde_hom_ext_appTop {P : ModuleCat R} {M : (Spec R).Modules}
    {f g : tilde P ⟶ M}
    (h : ∀ x : Γ(tilde P, ⊤), f.app ⊤ x = g.app ⊤ x) : f = g := by
  apply (tilde.adjunction.homEquiv P M).injective
  simp only [Adjunction.homEquiv_unit]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact h ((tilde.isoTop P).hom x)

set_option maxHeartbeats 1100000 in
-- The top evaluation is exactly the linear unit of the tilde-Gamma adjunction.
private theorem tilde_smul_appTop {P Q : ModuleCat R} (a : P ⟶ Q) (r : R)
    (x : Γ(tilde P, ⊤)) :
    (tilde.map (ModuleCat.ofHom (r • a.hom))).app ⊤ x =
      r • (tilde.map a).app ⊤ x := by
  let p := tilde.isoTop P
  let q := tilde.isoTop Q
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso p.hom).surjective x
  have hl := ConcreteCategory.congr_hom (tilde.toOpen_map_app
    (ModuleCat.ofHom (r • a.hom)) ⊤) y
  have hr := ConcreteCategory.congr_hom (tilde.toOpen_map_app a ⊤) y
  change (tilde.map (ModuleCat.ofHom (r • a.hom))).app ⊤ (p.hom y) =
    q.hom (r • a.hom y) at hl
  change (tilde.map a).app ⊤ (p.hom y) = q.hom (a.hom y) at hr
  rw [hl, hr, q.hom.hom.map_smul]

set_option maxHeartbeats 2400000 in
-- Read the two sheaf numerators and their evaluation factors in the same affine source and target.
/-- Two maps of the actual affine modules agree when the numerator
and conductor evaluation carry the same invertible scalar in the
associated affine frames. -/
theorem actualAffineAssociatedMaps_eq_of_commonUnitFactor
    {P Q : ModuleCat R} {L M N : (Spec R).Modules}
    (source : L ≅ tilde P) (target : N ≅ tilde Q)
    (f g : L ⟶ M) (a b : M ⟶ N) [IsIso b] (u : Rˣ)
    (e : P ⟶ Q)
    (hf : f ≫ a ≫ target.hom = source.hom ≫ tilde.map (ModuleCat.ofHom ((u : R) • e.hom)))
    (hg : g ≫ b ≫ target.hom = source.hom ≫ tilde.map e)
    (hEval : ∀ z : Γ(M, ⊤), a.app ⊤ z =
      ((Spec R).presheaf.map (homOfLE (show (⊤ : (Spec R).Opens) ≤ ⊤ from le_rfl)).op)
        ((Scheme.ΓSpecIso R).inv (u : R)) • b.app ⊤ z) :
    f = g := by
  have hEvalR (z : Γ(M, ⊤)) : a.app ⊤ z = (u : R) • b.app ⊤ z := by
    rw [Scheme.Modules.smul_Spec_def]
    exact hEval z
  apply (cancel_epi source.inv).mp
  apply tilde_hom_ext_appTop
  intro x
  let y := source.inv.app ⊤ x
  change f.app ⊤ y = g.app ⊤ y
  let w := b ≫ target.hom
  have hi : Function.Injective (w.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso ((Scheme.Modules.toPresheaf (Spec R) ⋙
      (evaluation _ _).obj (op ⊤)).map w)).injective
  apply hi
  have hF := congrArg (fun z : L ⟶ tilde Q ↦ z.app ⊤ y) hf
  have hG := congrArg (fun z : L ⟶ tilde Q ↦ z.app ⊤ y) hg
  simp only [schemeHom_comp_apply, hEvalR] at hF hG
  have he : target.hom.app ⊤ ((u : R) • b.app ⊤ (f.app ⊤ y)) =
      (u : R) • target.hom.app ⊤ (b.app ⊤ (f.app ⊤ y)) := by
    exact ((modulesSpecToSheaf.map target.hom).1.app (op ⊤)).hom.map_smul _ _
  rw [he, tilde_smul_appTop e (u : R) (source.hom.app ⊤ y), ← hG] at hF
  exact u.isUnit.smul_left_cancel.mp hF

end WP.AlgebraicGeometry.MarkedCurves
