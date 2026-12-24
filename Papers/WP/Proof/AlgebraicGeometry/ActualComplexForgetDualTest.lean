import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetVerticalNatural
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDualSmoothLift
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceUnramified

/-! Lifts and uniqueness of first-order tests on the etale projection charts. -/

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

namespace Jet

open PencilSlice

abbrev dual := TrivSqZeroExt ℂ ℂ

abbrev D := Spec (CommRingCat.of dual)

abbrev quotient : dual →+* ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
abbrev red : k ⟶ D := sp quotient
abbrev base : D ⟶ k := Spec.algebraMap ℂ dual

theorem section_eq : red ≫ base = 𝟙 _ := by
  rw [red,sp,base,Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact Spec.map_id _

theorem nil : IsNilpotent red.ker := by
  apply nilpotent_kernel
  refine ⟨2, ?_⟩
  change RingHom.ker quotient ^ 2 = ⊥
  rw [pow_two, eq_bot_iff]
  apply Ideal.mul_le.mpr
  intro x hx y hy
  change x.fst = 0 at hx
  change y.fst = 0 at hy
  change x * y = 0
  exact TrivSqZeroExt.ext (by simp [hx]) (by simp [hx, hy])

theorem closed : IsClosedImmersion red :=
  IsClosedImmersion.spec_of_surjective _ (fun z => ⟨(z,0),rfl⟩)

variable {S T X : Scheme.{0}}

theorem ext (f : S ⟶ T) [FormallyUnramified f] {a b : D ⟶ S}
    (h : red ≫ a = red ≫ b) (he : a ≫ f = b ≫ f) : a = b := by
  let _ := closed
  exact FormallyUnramified.hom_ext red nil f h he

theorem constant (f : S ⟶ T) [FormallyUnramified f] {a : D ⟶ S} {b : k ⟶ T}
    (he : a ≫ f = base ≫ b) : a = base ≫ red ≫ a := by
  apply Jet.ext f
  · rw [← Category.assoc,section_eq,Category.id_comp]
  rw [Category.assoc,Category.assoc,he,← Category.assoc red,section_eq,Category.id_comp]

theorem lift (f : S ⟶ T) [Smooth f] (a : D ⟶ T) (b : k ⟶ S)
    (h : red ≫ a = b ≫ f) : ∃ u : D ⟶ S, red ≫ u = b ∧ u ≫ f = a :=
  dual_smooth_lift f b (by rw [Scheme.Hom.smoothLocus_eq_top]; trivial) a h

theorem stalk (a : D ⟶ X) (b : k ⟶ X) (h : red ≫ a = b) :
    ∃ u : D ⟶ Spec (X.presheaf.stalk (b (IsLocalRing.closedPoint ℂ))),
      red ≫ u = Spec.map (Scheme.stalkClosedPointTo b) ∧
      u ≫ X.fromSpecStalk (b (IsLocalRing.closedPoint ℂ)) = a := by
  let y := b (IsLocalRing.closedPoint ℂ)
  have hx : a (IsLocalRing.closedPoint dual) = y := by
    let _ : IsLocalHom (CommRingCat.ofHom quotient).hom :=
      .of_surjective _ (fun z => ⟨(z,0),rfl⟩)
    have hr : red (IsLocalRing.closedPoint ℂ) = IsLocalRing.closedPoint dual :=
      Spec_closedPoint (f := CommRingCat.ofHom quotient)
    rw [← hr,← Scheme.Hom.comp_apply,h]
  have ex : ∃ u : D ⟶ Spec (X.presheaf.stalk y), u ≫ X.fromSpecStalk y = a := by
    rw [← hx]
    exact ⟨_,Scheme.Spec_stalkClosedPointTo_fromSpecStalk a⟩
  obtain ⟨u,hu⟩ := ex
  refine ⟨u,?_,hu⟩
  apply (cancel_mono (X.fromSpecStalk y)).mp
  rw [Category.assoc,hu,h]
  exact (Scheme.Spec_stalkClosedPointTo_fromSpecStalk b).symm

end Jet

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
