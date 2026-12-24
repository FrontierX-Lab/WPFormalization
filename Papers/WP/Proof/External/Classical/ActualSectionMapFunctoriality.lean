import Papers.WP.Proof.External.Classical.ActualIteratedLineFunctor

/-! Functoriality and the exact image dimension for native global sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


variable {K : Type} [Field K] {T : Scheme.{0}} (q : T ⟶ Spec (CommRingCat.of K))
    {A B C : T.Modules}

abbrev globalSpace (A : T.Modules) := actualNativeAffineModuleCohomology q A 0

theorem global_comp (f : A ⟶ B) (g : B ⟶ C) (x : globalSpace q A) :
    nativeMap q (f ≫ g) 0 x = nativeMap q g 0 (nativeMap q f 0 x) := by
  let _ := structureHasExt T
  let F := SheafOfModules.toSheaf T.ringCatSheaf
  change Sheaf.H.map (F.map (f ≫ g)) 0 x = _
  rw [F.map_comp, Sheaf.H.map_comp_apply]
  rfl

theorem global_zero (x : globalSpace q A) : nativeMap q (0 : A ⟶ B) 0 x = 0 := by
  let _ := structureHasExt T
  let F := SheafOfModules.toSheaf T.ringCatSheaf
  let e := Sheaf.H.equiv₀ (F.obj B) (isTerminalTop : IsTerminal (⊤ : T.Opens))
  change Sheaf.H.map (F.map (0 : A ⟶ B)) 0 x = 0
  apply e.injective
  rw [map_zero]
  exact (Sheaf.H.equiv₀_naturality isTerminalTop (F.map (0 : A ⟶ B)) x).symm

def globalIso (e : A ≅ B) : globalSpace q A ≃ₗ[K] globalSpace q B := by
  let _ := structureHasExt T
  let f := (SheafOfModules.toSheaf T.ringCatSheaf).mapIso e
  refine { __ := nativeMap q e.hom 0, invFun := nativeMap q e.inv 0,
           left_inv := ?_, right_inv := ?_ }
  · intro x
    change Sheaf.H.map f.inv 0 (Sheaf.H.map f.hom 0 x) = x
    rw [← Sheaf.H.map_comp_apply, f.hom_inv_id, Sheaf.H.map_id_apply]
  · intro x
    change Sheaf.H.map f.hom 0 (Sheaf.H.map f.inv 0 x) = x
    rw [← Sheaf.H.map_comp_apply, f.inv_hom_id, Sheaf.H.map_id_apply]

theorem global_injective (f : A ⟶ B) [Mono f] : Function.Injective (nativeMap q f 0) := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  exact nativeMap_injective q S { exact := ShortComplex.exact_cokernel f }

theorem global_rank_step (S : ShortComplex T.Modules) (h : S.ShortExact)
    (hb : Module.Finite K (globalSpace q S.X₂)) :
    Module.finrank K (globalSpace q S.X₂) = Module.finrank K (globalSpace q S.X₁) +
      Module.finrank K (nativeMap q S.g 0).range := by
  have hr := (nativeMap q S.g 0).finrank_range_add_finrank_ker
  rw [(nativeMap_exact q S h 0).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (nativeMap_injective q S h), add_comm] at hr
  exact hr.symm

end WP.NefFoundations.NativeCuts
