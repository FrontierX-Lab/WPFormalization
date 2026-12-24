import Papers.WP.Proof.AlgebraicGeometry.ActualNodalMarkedSmoothReflection
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilEtaleTangent

/-! Dual-number sections at smooth points and reflection on actual fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

open WP.Geometry.Prestable

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "A" => TrivSqZeroExt ℂ ℂ
local notation "D" => Spec (CommRingCat.of (A))
local notation "u" => AlgHom.toRingHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ)
local notation "red" => Spec.map (CommRingCat.ofHom (u))

variable {X Y : Scheme.{0}} {g n : ℕ}

private theorem dual_section (q : Y ⟶ D) [Smooth q] (z : K ⟶ Y) (hz : z ≫ q = red) :
    ∃ b : D ⟶ Y, red ≫ b = z ∧ b ≫ q = 𝟙 _ := by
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
  have he : m.comp f = u := by
    have hh : Spec.map (CommRingCat.ofHom m) ≫ Spec.map (CommRingCat.ofHom f) = red := by
      rw [hm, hf, ← Category.assoc, hv, hz]
    rw [← Spec.map_comp] at hh
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hh)
  let : Algebra (A) B := f.toAlgebra
  have : Algebra.Smooth (A) B :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      (show Smooth (Spec.map (CommRingCat.ofHom f)) from by rw [hf]; infer_instance))
  let : Algebra (A) ℂ := (u).toAlgebra
  let w : B →ₐ[A] ℂ := ⟨m, fun a => DFunLike.congr_fun he a⟩
  have h2 : IsNilpotent (RingHom.ker (u)) := by
    refine ⟨2, ?_⟩
    change RingHom.ker (u) ^ 2 = ⊥
    rw [pow_two, eq_bot_iff]
    apply Ideal.mul_le.mpr
    intro x hx y hy
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    change x * y = 0
    exact TrivSqZeroExt.ext (by simp [hx]) (by simp [hx, hy])
  let l : (A) →ₐ[A] ℂ := ⟨u, fun _ => rfl⟩
  have hl : Function.Surjective l := fun a => ⟨(a, 0), rfl⟩
  let b := Algebra.FormallySmooth.liftOfSurjective w l hl h2
  refine ⟨Spec.map (CommRingCat.ofHom b.toRingHom) ≫ j, ?_, ?_⟩
  · rw [← Category.assoc, ← Spec.map_comp, ← hv, ← hm]
    apply congrArg (fun j' => j' ≫ j)
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext
      (Algebra.FormallySmooth.liftOfSurjective_apply w l hl h2)))
  rw [Category.assoc, ← hf, ← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext b.commutes))

theorem dual_smooth_lift (q : Y ⟶ X) [LocallyOfFinitePresentation q]
    (y : K ⟶ Y) (hy : y (IsLocalRing.closedPoint ℂ) ∈ q.smoothLocus)
    (t : D ⟶ X) (ht : red ≫ t = y ≫ q) :
    ∃ b : D ⟶ Y, red ≫ b = y ∧ b ≫ q = t := by
  let j := q.smoothLocus.ι
  have hsub : Set.range y ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
    exact ⟨⟨_, hy⟩, rfl⟩
  let a := IsOpenImmersion.lift j y hsub
  have ha : a ≫ j = y := IsOpenImmersion.lift_fac _ _ _
  let r := j ≫ q
  have hr : Smooth r := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    ext z
    exact ⟨fun _ => trivial, fun _ => z.property⟩
  have hw : a ≫ r = red ≫ t := by rw [← Category.assoc, ha, ht]
  let z := pullback.lift a (red) hw
  obtain ⟨s, hs, hq⟩ := dual_section (pullback.snd r t) z (pullback.lift_snd _ _ _)
  refine ⟨s ≫ pullback.fst r t ≫ j, ?_, ?_⟩
  · rw [← Category.assoc, hs, pullback.lift_fst_assoc, ha]
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, hq, Category.id_comp]

theorem nonsmooth_fibre_mark (F : StableMarkedCurveFamily X g n)
    (y : K ⟶ F.prestable.curve)
    (hy : letI := F.prestable.lfp
          y (IsLocalRing.closedPoint ℂ) ∉ F.prestable.projection.smoothLocus) :
    ¬ SmoothAt (pullback.snd F.prestable.projection (y ≫ F.prestable.projection))
      (pullback.lift y (𝟙 _) (Category.id_comp _).symm (IsLocalRing.closedPoint ℂ)) := by
  intro h
  let f := F.prestable.projection
  let b := y ≫ f
  let z : K ⟶ pullback f b := pullback.lift y (𝟙 _) (Category.id_comp _).symm
  let p := pullback.snd f b
  let x := IsLocalRing.closedPoint ℂ
  have hz : p (z x) = x := by rw [← Scheme.Hom.comp_apply, pullback.lift_snd]; rfl
  obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback p ((K).fromSpecResidueField x)) (z x)
    (IsLocalRing.closedPoint ((K).residueField x))
    (by rw [hz, Scheme.fromSpecResidueField_apply])
  have hs := smoothAt_of_fieldPullback
    (IsPullback.of_hasPullback p ((K).fromSpecResidueField x)) w (by rw [hw]; exact h)
  have hm := actualMarkedSmoothLocus_of_fibreLift F (IsPullback.of_hasPullback f b) x w hs
  change pullback.fst f b (pullback.fst p ((K).fromSpecResidueField x) w) ∈ _ at hm
  rw [hw, ← Scheme.Hom.comp_apply, pullback.lift_fst] at hm
  exact hy hm

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
