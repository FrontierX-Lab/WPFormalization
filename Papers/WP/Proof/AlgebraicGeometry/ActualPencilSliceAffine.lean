import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceAdjustment

/-! Tangent coordinates selected on the parameter space of marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice


variable {R S : Type} [CommRing R] [CommRing S]

theorem center {ι : Type} {a b : R →+* S} {w : S →+* ℂ} {c : ℂ →+* R}
    {x : ι → R} (hc : b.comp c = a.comp c) (h : Coordinates a w (b ∘ x))
    (u : ι → ℂ) : Coordinates a w (b ∘ fun i => x i - c (u i)) := by
  have e (D : tangent a w) (i : ι) :
      D.val (b (x i - c (u i))) = D.val (b (x i)) := by
    have h₁ : D.val (b (c (u i))) = 0 := by
      rw [show b (c _) = a (c (u i)) from DFunLike.congr_fun hc _]
      exact D.property.2.2 _
    have h₂ := D.property.1 (b (x i - c (u i))) (b (c (u i)))
    rw [← map_add, sub_add_cancel, h₁, add_zero] at h₂
    exact h₂.symm
  intro r
  simp only [Function.comp_apply, e]
  exact h r

theorem adjustment_affine (a b : R →+* S) (d : S →+* R)
    (ha : d.comp a = RingHom.id R) (hb : d.comp b = RingHom.id R)
    (c : ℂ →+* R) (p : R →+* ℂ) (hp : p.comp c = RingHom.id ℂ)
    [LocallyOfFiniteType (sp c)] [LocallyOfFiniteType (sp a)]
    (j : Spec (CommRingCat.of S) ⟶ pullback (sp c) (sp c)) [FormallyUnramified j]
    (ha' : j ≫ pullback.fst (sp c) (sp c) = sp a)
    (hb' : j ≫ pullback.snd (sp c) (sp c) = sp b)
    (h : Condition (sp a) (sp c)) :
    ∃ (Z : Scheme.{0}) (k : Z ⟶ Spec (CommRingCat.of R)),
      LocallyOfFiniteType k ∧ Mono k ∧ (∃ t, t ≫ k = sp p) ∧
      Adjustment (sp a) (sp b) (sp d) k := by
  let : Algebra ℂ R := c.toAlgebra
  let : Algebra ℂ S := (a.comp c).toAlgebra
  let : Algebra.FiniteType ℂ R := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (inferInstance : LocallyOfFiniteType (sp c)))
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  let : Algebra.FiniteType ℂ S := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (show LocallyOfFiniteType (sp (a.comp c)) by rw [sp_comp]; infer_instance))
  have hc : b.comp c = a.comp c := by
    apply sp_inj
    rw [sp_comp, sp_comp, ← hb', ← ha', Category.assoc, Category.assoc, pullback.condition]
  let f : R →ₐ[ℂ] S := ⟨a, fun _ => rfl⟩
  let w : S →ₐ[ℂ] ℂ := ⟨p.comp d, fun r => by
    have hw : (p.comp d).comp (a.comp c) = RingHom.id ℂ := by
      rw [RingHom.comp_assoc, ← RingHom.comp_assoc _ a d, ha, RingHom.id_comp, hp]
    exact DFunLike.congr_fun hw r⟩
  obtain ⟨ι, _, x, hx⟩ := select_on_parameter a w.toRingHom b j ha' hb' c rfl
  let y := fun i => x i - c (p (x i))
  have hy := center hc hx (fun i => p (x i))
  obtain ⟨r, hr, he⟩ := etale_chart (b ∘ y) f w h.lifts hy
  let C := cut y (d r)
  obtain ⟨t, ht⟩ := C.lift p (by
    intro i
    rw [show y i = _ from rfl, map_sub, ← RingHom.comp_apply, hp, RingHom.id_apply, sub_self])
    (isUnit_iff_ne_zero.mpr hr)
  exact ⟨_, sp C.k, C.finite_type, C.mono, ⟨sp t, by rw [← sp_comp, ht]⟩,
    adjust a b d ha hb y r C he⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
