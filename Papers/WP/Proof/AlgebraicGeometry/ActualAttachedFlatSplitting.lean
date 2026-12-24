import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedStableFamilies
import Papers.WP.Proof.AlgebraicGeometry.ActualFlatPointwiseChartDescent

/-! Split the flatness test for a closed union into the two branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

open TensorProduct

private theorem pair_flat {R B C : Type} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] [Module.Flat R B] [Module.Flat R C] :
    Module.Flat R (B × C) := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro M N _ _ _ _ f hf
  let g := (f.lTensor B).prodMap (f.lTensor C)
  have hg : Function.Injective g := by
    intro x y e
    exact Prod.ext (Module.Flat.lTensor_preserves_injective_linearMap f hf (congrArg Prod.fst e))
      (Module.Flat.lTensor_preserves_injective_linearMap f hf (congrArg Prod.snd e))
  have he (w : (B × C) ⊗[R] M) : prodLeft R R B C N (f.lTensor (B × C) w) =
      g (prodLeft R R B C M w) := by
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨u,v⟩ := x
      rw [LinearMap.lTensor_tmul, prodLeft_tmul, prodLeft_tmul]
      rfl
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  intro x y h
  apply (prodLeft R R B C M).injective
  exact hg (by rw [← he, ← he, h])

theorem pair_split {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    (t : R →+* A) (u : A →+* B) (v : A →+* C) (f : B →+* A) (g : C →+* A)
    (hu : (u.comp t).Flat) (hv : (v.comp t).Flat)
    (h : ∀ x, u x = 0 → v x = 0 → x = 0)
    (hf : f.comp (u.comp t) = t) (hg : g.comp (v.comp t) = t)
    (i : u.comp f = RingHom.id B) (j : v.comp g = RingHom.id C)
    (e : ∀ x, u (g (v x)) = u (g (v (f (u x))))) : t.Flat := by
  let _ := t.toAlgebra
  let _ := (u.comp t).toAlgebra
  let _ := (v.comp t).toAlgebra
  let _ : Module.Flat R B := hu
  let _ : Module.Flat R C := hv
  let l : A →ₐ[R] B := ⟨u, fun _ => rfl⟩
  let m : A →ₐ[R] C := ⟨v, fun _ => rfl⟩
  let a : B →ₐ[R] A := ⟨f, fun x => DFunLike.congr_fun hf x⟩
  let b : C →ₐ[R] A := ⟨g, fun x => DFunLike.congr_fun hg x⟩
  let d := (a.toLinearMap - b.toLinearMap.comp (m.toLinearMap.comp a.toLinearMap))
  let _ := pair_flat (R := R) (B := B) (C := C)
  change Module.Flat R A
  apply Module.Flat.of_retract (l.toLinearMap.prod m.toLinearMap)
    (d.coprod b.toLinearMap)
  ext x
  change f (u x) - g (v (f (u x))) + g (v x) = x
  apply sub_eq_zero.mp
  apply h
  · rw [map_sub,map_add,map_sub,← e, show u (f (u x)) = u x from DFunLike.congr_fun i _]
    abel
  · rw [map_sub,map_add,map_sub,show v (g (v (f (u x)))) = v (f (u x)) from
      DFunLike.congr_fun j _, show v (g (v x)) = v x from DFunLike.congr_fun j _]
    abel

theorem single_split {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    (t : R →+* A) (u : A →+* B) (hu : (u.comp t).Flat) (h : Function.Surjective u)
    (e : ∀ x, u x = 0 → x = 0) : t.Flat := by
  have hi : Function.Injective u := (injective_iff_map_eq_zero u).mpr e
  let w := RingEquiv.ofBijective u ⟨hi,h⟩
  have eq : w.symm.toRingHom.comp (u.comp t) = t := by
    ext x
    exact w.symm_apply_apply (t x)
  exact eq ▸ RingHom.Flat.respectsIso.1 _ w.symm hu

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
