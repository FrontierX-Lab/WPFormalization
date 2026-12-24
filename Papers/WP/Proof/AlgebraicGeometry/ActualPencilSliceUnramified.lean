import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceTangent

import Papers.WP.Proof.Geometry.Node.OriginalMarkedIdealSheaf
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-! Tangent coordinates selected on the parameter space of marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.OriginalMarkedCartier
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

variable {K R S B : Type} [Field K] [CommRing R] [CommRing S] [CommRing B]
    (a : R →+* S) (w : S →+* K)

abbrev sp (f : R →+* S) := Spec.map (CommRingCat.ofHom f)

theorem sp_comp {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    sp (g.comp f) = sp g ≫ sp f := by
  rw [sp, CommRingCat.ofHom_comp, Spec.map_comp]

theorem sp_inj {f g : R →+* S} (e : sp f = sp g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective e)

theorem nilpotent_kernel {f : R →+* S} (h : IsNilpotent (RingHom.ker f)) :
    IsNilpotent (sp f).ker := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  change (sp f).ker ^ n = ⊥
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, sp, specMap_kernel_top,
    Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  let e := (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
  apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
  change ((Ideal.comap e.toRingHom (RingHom.ker f)) ^ n).map e.toRingHom =
    (⊥ : Ideal _).map e.toRingHom
  rw [Ideal.map_pow, Ideal.map_comap_of_surjective e.toRingHom e.surjective, Ideal.map_bot]
  exact hn

open TrivSqZeroExt

private def direction (D : tangent a w) : S →+* K[ε] where
  toFun z := (w z, D.val z)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simpa using D.property.2.2 (0 : R))
  map_one' := TrivSqZeroExt.ext (map_one _) (by simpa using D.property.2.2 (1 : R))
  map_add' := fun x y => TrivSqZeroExt.ext (map_add w x y) (D.property.1 x y)
  map_mul' := fun x y => TrivSqZeroExt.ext (map_mul w x y) (D.property.2.1 x y)

variable {C : Scheme.{0}} {u : Spec (CommRingCat.of R) ⟶ C}
    {v : Spec (CommRingCat.of B) ⟶ C} (b : B →+* S)
    (j : Spec (CommRingCat.of S) ⟶ pullback u v) [FormallyUnramified j]
    (ha : j ≫ pullback.fst u v = sp a) (hb : j ≫ pullback.snd u v = sp b)

include ha hb in
theorem separates (D : tangent a w) (h : ∀ y, D.val (b y) = 0) : D = 0 := by
  let f := (fstHom K K K).toRingHom
  let : IsClosedImmersion (sp f) := IsClosedImmersion.spec_of_surjective _
    (fun z => ⟨(z, 0), rfl⟩)
  have hn : IsNilpotent (sp f).ker := by
    apply nilpotent_kernel
    refine ⟨2, ?_⟩
    change RingHom.ker f ^ 2 = ⊥
    rw [pow_two, eq_bot_iff]
    apply Ideal.mul_le.mpr
    intro x hx y hy
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    change x * y = 0
    exact TrivSqZeroExt.ext (by simp [hx]) (by simp [hx, hy])
  have he : sp (direction a w D) = sp (direction a w 0) := by
    apply FormallyUnramified.hom_ext (sp f) hn j
    · rw [← sp_comp, ← sp_comp]
      rfl
    apply pullback.hom_ext
    · rw [Category.assoc, ha, Category.assoc, ha, ← sp_comp, ← sp_comp]
      exact congrArg sp (RingHom.ext fun x => TrivSqZeroExt.ext rfl (D.property.2.2 x))
    rw [Category.assoc, hb, Category.assoc, hb, ← sp_comp, ← sp_comp]
    exact congrArg sp (RingHom.ext fun x => TrivSqZeroExt.ext rfl (h x))
  exact Subtype.ext (funext fun z => congrArg (fun g => (g z).snd) (sp_inj he))

include ha hb in
theorem select_on_parameter [Algebra K S] [Algebra.FiniteType K S] (c : K →+* R)
    (hc : a.comp c = algebraMap K S) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → B), Coordinates a w (b ∘ x) := by
  have := tangent_finite a w c hc
  exact select a w b (separates a w b j ha hb)

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
