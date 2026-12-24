import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTargetSectionMap
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.FractionRing

/-! Lift the actual generic map to the proper target and retain its affine
derivative detection at the very same field-valued point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The two actual affine base morphisms compose along the given scalar tower. -/
theorem actualSpecAlgebraMap_scalarTower (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] :
    Spec.algebraMap A B ≫ Spec.algebraMap R A = Spec.algebraMap R B := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R A B).symm)

section Lift

variable {V : Type} [CommRing V] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of V)) (p : Y ⟶ Spec (CommRingCat.of V)) [IsProper p]
    (K : Type) [Field K] [Algebra V K] (B L : Type) [CommRing B] [IsDomain B]
    [ValuationRing B] [Field L] [Algebra V B] [Algebra V L] [Algebra B L] [Algebra K L]
    [IsScalarTower V B L] [IsScalarTower V K L] [IsFractionRing B L]

/-- Properness of the original target extends the given generic map along a
single valuation test, with both original arrows recorded. -/
theorem actualGenericMap_liftAtValuation
    (f : pullback q (Spec.algebraMap V K) ⟶ pullback p (Spec.algebraMap V K))
    (hf : f ≫ pullback.snd p (Spec.algebraMap V K) = pullback.snd q (Spec.algebraMap V K))
    (b : Spec (CommRingCat.of B) ⟶ X) (hb : b ≫ q = Spec.algebraMap V B) :
    ∃ (u : Spec (CommRingCat.of L) ⟶ pullback q (Spec.algebraMap V K))
      (a : Spec (CommRingCat.of B) ⟶ Y),
      u ≫ pullback.fst q (Spec.algebraMap V K) = Spec.algebraMap B L ≫ b ∧
      u ≫ pullback.snd q (Spec.algebraMap V K) = Spec.algebraMap K L ∧
      a ≫ p = Spec.algebraMap V B ∧
      Spec.algebraMap B L ≫ a = u ≫ f ≫ pullback.fst p (Spec.algebraMap V K) := by
  let i := Spec.algebraMap V K
  have hw : (Spec.algebraMap B L ≫ b) ≫ q = Spec.algebraMap K L ≫ i := by
    rw [Category.assoc, hb, actualSpecAlgebraMap_scalarTower,
      show i = Spec.algebraMap V K from rfl, actualSpecAlgebraMap_scalarTower]
  let u := pullback.lift _ _ hw
  have hu : u ≫ pullback.snd q i = Spec.algebraMap K L := pullback.lift_snd _ _ _
  have hs : (u ≫ f ≫ pullback.fst p i) ≫ p = Spec.algebraMap B L ≫ Spec.algebraMap V B := by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc f, hf,
      ← Category.assoc, hu, ← hw, Category.assoc, hb]
  let sq : ValuativeCommSq p :=
    { R := B, K := L, i₁ := u ≫ f ≫ pullback.fst p i, i₂ := Spec.algebraMap V B
      commSq := ⟨hs⟩ }
  have hp : IsProper p := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp
  have hv : ValuativeCriterion p := hp.1.1.1
  obtain ⟨a, ha, ha'⟩ := (hv.existence sq).exists_lift
  exact ⟨u, a, pullback.lift_fst _ _ _, hu, ha', ha⟩

end Lift

section Detection

variable {R A B L : Type} [CommRing R] [CommRing A] [CommRing B] [IsDomain B]
    [Field L] [Algebra B L] [IsFractionRing B L] [Algebra R B]

private theorem nonzeroOnAffine (γ : Derivation R B B) (hγ : ∃ b, γ b ≠ 0)
    (φ : A →+* B) (hφ : ((algebraMap B L).comp φ).SurjectiveOnStalks) :
    ∃ a, γ (φ a) ≠ 0 := by
  obtain ⟨b, hb⟩ := hγ
  obtain ⟨x, r, c, hc, hr, he⟩ :=
    RingHom.surjectiveOnStalks_iff_forall_ideal.mp hφ ⊥ bot_ne_top (algebraMap B L b)
  change c ≠ 0 at hc
  change algebraMap B L (φ r) ≠ 0 at hr
  have hr' : φ r ≠ 0 := fun h => hr (by rw [h, map_zero])
  have hx : φ r * b = φ x := by
    apply IsFractionRing.injective B L
    rw [map_mul]
    rw [mul_assoc] at he
    exact mul_left_cancel₀ hc he
  by_contra! h
  have hz := congrArg γ hx
  rw [Derivation.leibniz, h r, h x, smul_zero, add_zero, smul_eq_mul] at hz
  exact hb ((mul_eq_zero.mp hz).resolve_left hr')

/-- The original proper lift still detects a nonzero relative derivative on every
affine target containing its closed point, by clearing a generic denominator. -/
theorem actualValuationLift_nonzeroDerivative {X : Scheme.{0}}
    (a : Spec (CommRingCat.of B) ⟶ X) [SurjectiveOnStalks (Spec.algebraMap B L ≫ a)]
    {U : X.Opens} (hU : IsAffineOpen U) (ha : a ⁻¹ᵁ U = ⊤)
    (γ : Derivation R B B) (hγ : ∃ b, γ b ≠ 0) :
    ∃ x, γ (affineTargetSectionMap a ha x) ≠ 0 := by
  let φ := affineTargetSectionMap a ha
  let p := Spec.algebraMap B L ≫ Spec.map φ
  let : SurjectiveOnStalks (p ≫ hU.fromSpec) := by
    unfold p φ
    rw [Category.assoc, specMap_affineTargetSectionMap]
    infer_instance
  have hp : SurjectiveOnStalks p := SurjectiveOnStalks.of_comp p hU.fromSpec
  unfold p Spec.algebraMap at hp
  rw [← Spec.map_comp] at hp
  exact nonzeroOnAffine (L := L) γ hγ φ.hom (SurjectiveOnStalks.Spec_iff.mp hp)

end Detection

section GenericImage

variable {V K B L : Type} [CommRing V] [IsDomain V] [Field K] [Algebra V K]
    [IsFractionRing V K] [CommRing B] [IsDomain B] [Field L] [Algebra B L]
    [IsFractionRing B L] {X Y : Scheme.{0}}

private theorem flatOfMonoComp {Z : Scheme.{0}} (i : X ⟶ Y) (f : Y ⟶ Z)
    [Mono f] [Flat (i ≫ f)] : Flat i :=
  MorphismProperty.of_isPullback (P := @Flat)
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) (g := f) (snd := i)
      (f := i ≫ f) ⟨Category.id_comp _⟩) inferInstance

private theorem flatFraction (R D : Type) [CommRing R] [IsDomain R] [Field D]
    [Algebra R D] [IsFractionRing R D] : Flat (Spec.algebraMap R D) :=
  (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    ((RingHom.flat_algebraMap_iff (R := R) (S := D)).mpr (IsLocalization.flat D R⁰))

/-- The generic arrow is flat over the target curve. This only concerns the
field-valued point, so it does not assert flatness of the valuative lift. -/
theorem actualGenericMap_flat (q : X ⟶ Spec (CommRingCat.of V))
    (p : Y ⟶ Spec (CommRingCat.of V))
    (f : pullback q (Spec.algebraMap V K) ⟶ pullback p (Spec.algebraMap V K)) [IsIso f]
    (b : Spec (CommRingCat.of B) ⟶ X) [Flat b]
    (u : Spec (CommRingCat.of L) ⟶ pullback q (Spec.algebraMap V K))
    (a : Spec (CommRingCat.of B) ⟶ Y)
    (hu : u ≫ pullback.fst q (Spec.algebraMap V K) = Spec.algebraMap B L ≫ b)
    (ha : Spec.algebraMap B L ≫ a = u ≫ f ≫ pullback.fst p (Spec.algebraMap V K)) :
    Flat (Spec.algebraMap B L ≫ a) := by
  let : IsPreimmersion (Spec.algebraMap V K) := IsPreimmersion.of_isLocalization V⁰
  let : Flat (Spec.algebraMap B L) := flatFraction B L
  let : Flat (Spec.algebraMap V K) := flatFraction V K
  let : Flat (u ≫ pullback.fst q (Spec.algebraMap V K)) := by rw [hu]; infer_instance
  let : Flat u := flatOfMonoComp u (pullback.fst q (Spec.algebraMap V K))
  rw [ha]
  infer_instance

omit [IsDomain B] [IsFractionRing B L] in
/-- A local equation of the Cartier marking divisor stays nonzero at the generic
point used in the valuative test, even if its special point lies on that divisor. -/
theorem actualGenericMap_nonzeroCartierEquation
    (a : Spec (CommRingCat.of B) ⟶ Y) [Flat (Spec.algebraMap B L ≫ a)]
    {U : Y.Opens} (hU : IsAffineOpen U) (ha : a ⁻¹ᵁ U = ⊤)
    {t : Γ(Y, U)} (ht : t ∈ nonZeroDivisorsRight Γ(Y, U)) :
    algebraMap B L (affineTargetSectionMap a ha t) ≠ 0 := by
  let φ := affineTargetSectionMap a ha
  let p := Spec.algebraMap B L ≫ Spec.map φ
  let : Flat (p ≫ hU.fromSpec) := by
    unfold p φ
    rw [Category.assoc, specMap_affineTargetSectionMap]
    infer_instance
  have hp := flatOfMonoComp p hU.fromSpec
  unfold p Spec.algebraMap at hp
  rw [← Spec.map_comp] at hp
  let ρ := (algebraMap B L).comp φ.hom
  let : Algebra Γ(Y, U) L := ρ.toAlgebra
  let : Module.Flat Γ(Y, U) L :=
    (RingHom.flat_algebraMap_iff (R := Γ(Y, U)) (S := L)).mp
      ((HasRingHomProperty.Spec_iff (P := @Flat)).mp hp)
  have hr := isRightRegular_iff_mem_nonZeroDivisorsRight.mpr ht
  have ht' : t ∈ (Γ(Y, U))⁰ :=
    isRegular_iff_mem_nonZeroDivisors.mp ⟨hr.left_of_commute (fun _ => Commute.all _ _), hr⟩
  change algebraMap Γ(Y, U) L t ≠ 0
  intro h
  exact one_ne_zero (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := L) ht'
    (show t • (1 : L) = t • (0 : L) by rw [Algebra.smul_def, h, zero_mul, smul_zero]))

omit [IsDomain V] [IsDomain B] in
/-- Restriction of the marked generic isomorphism to the local generic point
is surjective on stalks even if the generic point of the base is not open. -/
theorem actualGenericMap_surjectiveOnStalks (q : X ⟶ Spec (CommRingCat.of V))
    (p : Y ⟶ Spec (CommRingCat.of V))
    (f : pullback q (Spec.algebraMap V K) ⟶ pullback p (Spec.algebraMap V K)) [IsIso f]
    (b : Spec (CommRingCat.of B) ⟶ X) [IsPreimmersion b]
    (u : Spec (CommRingCat.of L) ⟶ pullback q (Spec.algebraMap V K))
    (a : Spec (CommRingCat.of B) ⟶ Y)
    (hu : u ≫ pullback.fst q (Spec.algebraMap V K) = Spec.algebraMap B L ≫ b)
    (ha : Spec.algebraMap B L ≫ a = u ≫ f ≫ pullback.fst p (Spec.algebraMap V K)) :
    SurjectiveOnStalks (Spec.algebraMap B L ≫ a) := by
  let : IsPreimmersion (Spec.algebraMap V K) := IsPreimmersion.of_isLocalization V⁰
  let : IsPreimmersion (Spec.algebraMap B L) := IsPreimmersion.of_isLocalization B⁰
  let : IsPreimmersion (u ≫ pullback.fst q (Spec.algebraMap V K)) := hu.symm ▸
    inferInstanceAs (IsPreimmersion (Spec.algebraMap B L ≫ b))
  let : IsPreimmersion u := IsPreimmersion.of_comp u (pullback.fst q (Spec.algebraMap V K))
  rw [ha]
  infer_instance

end GenericImage

end WP.AlgebraicGeometry.MarkedCurves
