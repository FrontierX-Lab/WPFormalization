import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetArc

/-! Lifting the center of a smooth chart to a map over the entire formal disc. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Arc

open PencilSlice


variable {X Y : Scheme.{0}} {g n : ℕ}

private theorem arc_section (q : Y ⟶ A) [Smooth q] (z : k ⟶ Y) (hz : z ≫ q = o) :
    ∃ b : A ⟶ Y, o ≫ b = z ∧ b ≫ q = 𝟙 _ := by
  obtain ⟨B, j, hj, t, ht⟩ := Scheme.exists_Spec_apply_eq (z (IsLocalRing.closedPoint ℂ))
  have hsub : Set.range z ⊆ Set.range j := by
    rintro _ ⟨v, rfl⟩
    exact ⟨t, ht.trans (congrArg z (Subsingleton.elim _ _))⟩
  let v := IsOpenImmersion.lift j z hsub
  have hv : v ≫ j = z := IsOpenImmersion.lift_fac _ _ _
  let f := (Spec.preimage (j ≫ q)).hom
  let m := (Spec.preimage v).hom
  have hf : Spec.map (CommRingCat.ofHom f) = j ≫ q := Spec.map_preimage _
  have hm : Spec.map (CommRingCat.ofHom m) = v := Spec.map_preimage _
  have he : m.comp f = aug := by
    have hh : Spec.map (CommRingCat.ofHom m) ≫ Spec.map (CommRingCat.ofHom f) = o := by
      rw [hm, hf, ← Category.assoc, hv, hz]
    rw [← Spec.map_comp] at hh
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hh)
  let : Algebra R B := f.toAlgebra
  have : Algebra.Smooth R B :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      (show Smooth (Spec.map (CommRingCat.ofHom f)) from by rw [hf]; infer_instance))
  let : Algebra R ℂ := (aug).toAlgebra
  let w : B →ₐ[R] ℂ := ⟨m, fun a => DFunLike.congr_fun he a⟩
  let l : R →ₐ[R] ℂ := ⟨aug,fun _ => rfl⟩
  have hl : Function.Surjective l := fun z => ⟨PowerSeries.C z,PowerSeries.constantCoeff_C _⟩
  let I := RingHom.ker l
  let _ : IsAdicComplete I R := by
    change IsAdicComplete (RingHom.ker aug) R
    rw [kernel]
    infer_instance
  let e : (R ⧸ I) ≃ₐ[R] ℂ := Ideal.quotientKerAlgEquivOfSurjective hl
  obtain ⟨b,hb⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (e.symm.toAlgHom.comp w)
  have h (y : B) : aug (b y) = m y := by
    have hh := congrArg e (AlgHom.congr_fun hb y)
    change aug (b y) = e (e.symm (m y)) at hh
    exact hh.trans (e.apply_symm_apply _)
  refine ⟨Spec.map (CommRingCat.ofHom b.toRingHom) ≫ j, ?_, ?_⟩
  · rw [← Category.assoc,o,sp,← Spec.map_comp,← hv,← hm]
    exact congrArg (fun p => Spec.map p ≫ j) (CommRingCat.hom_ext (RingHom.ext h))
  rw [Category.assoc, ← hf, ← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext b.commutes))

theorem lift (q : Y ⟶ X) [Smooth q] (t : A ⟶ X) (z : k ⟶ Y)
    (he : o ≫ t = z ≫ q) : ∃ u : A ⟶ Y, o ≫ u = z ∧ u ≫ q = t := by
  let v := pullback.lift z o he.symm
  obtain ⟨a,ha,hb⟩ := arc_section (pullback.snd q t) v (pullback.lift_snd _ _ _)
  refine ⟨a ≫ pullback.fst q t,?_,?_⟩
  · rw [← Category.assoc,ha]
    exact pullback.lift_fst _ _ _
  rw [Category.assoc,pullback.condition,← Category.assoc,hb,Category.id_comp]

end Arc

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
