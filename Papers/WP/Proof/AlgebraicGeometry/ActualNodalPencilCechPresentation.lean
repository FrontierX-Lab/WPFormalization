import Papers.WP.Proof.AlgebraicGeometry.ActualFinitePencilBaseCechModel
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationEtaleSection

/-! Integral properties of the finite two-open difference. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection


variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

theorem presentation_of_split (δ : M →ₗ[R] N) {T A B : ModuleCat.{0} R}
    [Module.Finite R A] [Module.Projective R B] [Module.Finite R B]
    (d : A →ₗ[R] B) (e : M ≃ₗ[R] T × A) (f : N ≃ₗ[R] T × B)
    (h : ∀ x, f (δ x) = (LinearMap.id.prodMap d) (e x)) :
    Module.FinitePresentation R (N ⧸ δ.range) := by
  let p := δ.range.mkQ.comp (f.symm.toLinearMap.comp (LinearMap.inr R T B))
  have hp (x : B) : p x = δ.range.mkQ (f.symm (0,x)) := rfl
  have hs : Function.Surjective p := by
    intro x
    obtain ⟨v,rfl⟩ := δ.range.mkQ_surjective x
    refine ⟨(f v).2,?_⟩
    rw [hp,eq_comm,← sub_eq_zero,← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨e.symm ((f v).1,0),f.injective ?_⟩
    rw [h,e.apply_symm_apply,map_sub,f.apply_symm_apply]
    ext <;> simp
  have he : p.ker = d.range := by
    ext x
    rw [LinearMap.mem_ker,hp,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨v,hv⟩
      have hw := congrArg f hv
      rw [h,f.apply_symm_apply] at hw
      exact ⟨(e v).2,congrArg Prod.snd hw⟩
    rintro ⟨v,rfl⟩
    refine ⟨e.symm (0,v),f.injective ?_⟩
    rw [h,e.apply_symm_apply,f.apply_symm_apply]
    rfl
  let _ := Module.finitePresentation_of_projective R B
  exact Module.finitePresentation_of_surjective p hs (he.symm ▸ Submodule.fg_range d)

open WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

theorem pencil_presentation {K : Type} [Field K] {ρ : Polynomial K →+* R} {Y : Scheme.{0}}
    (f : Y ⟶ Line K R ρ) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation (f ≫ toBase K R ρ)] (A : Y.Modules) [A.IsQuasicoherent]
    {ι : Type} (O : ι → Y.Opens)
    (G : ∀ i, A.over (O i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) :
    let F := (affineGroundModuleSheafFunctor (f ≫ toBase K R ρ)).obj A
    let U := fun b => f ⁻¹ᵁ (polynomialChart K R ρ b).opensRange
    Module.FinitePresentation R ((F.obj.obj (op (U false ⊓ U true))) ⧸
      (actualTwoOpenDifference F U).range) := by
  obtain ⟨T,C,D,d,e,a,_,_,_,_,h⟩ := ProjectiveH1.FinitePencil.model f A O G hO
  exact presentation_of_split _ d e a h

end WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection
