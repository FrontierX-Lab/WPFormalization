import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceEtaleLifts

/-! Tangent coordinates selected on the parameter space of marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice


variable {R A : Type} [CommRing R] [CommRing A] {ι : Type}

structure Cut (y : ι → R) (r : R) where
  B : Type
  [comm : CommRing B]
  k : R →+* B
  finite_type : LocallyOfFiniteType (sp k)
  mono : Mono (sp k)
  zero : ∀ i, k (y i) = 0
  unit : IsUnit (k r)
  lift : ∀ {T : Type} [CommRing T] (w : R →+* T), (∀ i, w (y i) = 0) → IsUnit (w r) →
    ∃ f : B →+* T, f.comp k = w

attribute [instance] Cut.comm

def cut (y : ι → R) (r : R) : Cut y r := by
  let I := Ideal.span (Set.range y)
  let q := Ideal.Quotient.mk I
  let B := Localization.Away (q r)
  let l := algebraMap (R ⧸ I) B
  let k := l.comp q
  have hp : sp k = sp l ≫ sp q := sp_comp q l
  let : IsOpenImmersion (sp l) := IsOpenImmersion.of_isLocalization (q r)
  let : IsClosedImmersion (sp q) := IsClosedImmersion.spec_of_surjective _
    Ideal.Quotient.mk_surjective
  refine { B := B, k := k, finite_type := by rw [hp]; infer_instance
           mono := by rw [hp]; infer_instance
           zero := ?_, unit := IsLocalization.Away.algebraMap_isUnit (S := B) (q r), lift := ?_ }
  · intro i
    have h : q (y i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_range_self _))
    change l (q (y i)) = _
    rw [h, map_zero]
  intro T _ w hw hr
  have hi : I ≤ RingHom.ker w := Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact hw i)
  let v := Ideal.Quotient.lift I w (fun _ hz => hi hz)
  have hv : v.comp q = w := Ideal.Quotient.lift_comp_mk _ _ _
  have hvr : IsUnit (v (q r)) := (show v (q r) = w r from DFunLike.congr_fun hv r).symm ▸ hr
  let f : B →+* T := IsLocalization.Away.lift (q r) hvr
  have hf : f.comp l = v := RingHom.ext (fun z =>
    IsLocalization.Away.lift_eq (S := B) (q r) hvr z)
  exact ⟨f, (RingHom.comp_assoc q l f).symm.trans ((congrArg (·.comp q) hf).trans hv)⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
