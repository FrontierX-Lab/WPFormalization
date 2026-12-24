import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAffineSpecialization

/-! Section frames of the logarithmic power on a general scheme base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}

theorem pull_correct (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (p : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (q : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of T))
    (b : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of R)) (he : q ≫ p = b) :
    (forward (cartesianStableFamilyDirectToIterated F p q b he)).comp (pull F b) =
      (forward (direct F p q)).comp (pull F (q ≫ p)) := by
  subst b
  have hE : cartesianStableFamilyDirectToIterated F p q (q ≫ p) rfl = direct F p q :=
    Iso.ext (Category.id_comp _)
  rw [hE]

theorem pull_algebra_twice [Algebra R T] [Algebra T D] [Algebra R D] [IsScalarTower R T D]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (e : Spec.algebraMap T D ≫ Spec.algebraMap R T = Spec.algebraMap R D) :
    (pull (cartesianStableFamily F (Spec.algebraMap R T)) (Spec.algebraMap T D)).comp
      (pull F (Spec.algebraMap R T)) =
      (forward (direct F (Spec.algebraMap R T) (Spec.algebraMap T D))).comp
        (pull F (Spec.algebraMap T D ≫ Spec.algebraMap R T)) :=
  (pull_comp (S := T) (T := D) F e).trans (pull_correct F _ _ _ e)

theorem pull_twice (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (p : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (q : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of T))
    (v : ringOf F) :
    pull (cartesianStableFamily F p) q (pull F p v) =
      forward (direct F p q) (pull F (q ≫ p) v) := by
  let _ : Algebra R T := (Spec.preimage p).hom.toAlgebra
  let _ : Algebra T D := (Spec.preimage q).hom.toAlgebra
  let _ : Algebra R D := ((algebraMap T D).comp (algebraMap R T)).toAlgebra
  let _ : IsScalarTower R T D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e : Spec.algebraMap T D ≫ Spec.algebraMap R T = Spec.algebraMap R D := by
    change Spec.map (Spec.preimage q) ≫ Spec.map (Spec.preimage p) = _
    rw [← Spec.map_comp]
    rfl
  have hp : Spec.algebraMap R T = p := Spec.map_preimage p
  have hq : Spec.algebraMap T D = q := Spec.map_preimage q
  have hh := pull_algebra_twice (T := T) (D := D) F e
  rw [hq,hp] at hh
  have hv := RingHom.congr_fun hh v
  rw [RingHom.comp_apply, RingHom.comp_apply] at hv
  exact hv

structure PowerFrame (F : StableMarkedCurveFamily S g n) (d r : ℕ) where
  val : ∀ {T : Type} [CommRing T] (q : Spec (CommRingCat.of T) ⟶ S),
    Fin r → ringOf (cartesianStableFamily F q)
  valid : ∀ {T : Type} [CommRing T] (q : Spec (CommRingCat.of T) ⟶ S),
    GivesBasis (cartesianStableFamily F q) d (val q)
  natural : ∀ {T D : Type} [CommRing T] [CommRing D] (q : Spec (CommRingCat.of T) ⟶ S)
      (v : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of T)) (i : Fin r),
    pull (cartesianStableFamily F q) v (val q i) =
      forward (direct F q v) (val (v ≫ q) i)

def PowerFrame.basis {F : StableMarkedCurveFamily S g n} (b : PowerFrame F d r)
    (q : Spec (CommRingCat.of T) ⟶ S) : SectionBasis (cartesianStableFamily F q) d r :=
  ⟨b.val q,(b.valid q).1,(b.valid q).2⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne
