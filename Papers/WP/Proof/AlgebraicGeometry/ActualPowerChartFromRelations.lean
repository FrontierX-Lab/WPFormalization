import Papers.WP.Proof.AlgebraicGeometry.ActualHomogeneousRatioRelations
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-! Maps on a homogeneous chart obtained from equations in a single
power. The two denominators can have different degrees and exponents. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open HomogeneousLocalization MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A B ι : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (G : ℕ → Submodule R A) [GradedAlgebra G]

private abbrev loc (s : A) := Localization (Submonoid.powers s)

private abbrev toLoc (s : A) := algebraMap A (loc s)

private theorem unitOfLoc (s : A) : IsUnit (toLoc s s) :=
  IsLocalization.map_units (loc s) (⟨s, 1, pow_one s⟩ : Submonoid.powers s)

private theorem fraction (s : A) {d : ℕ} (hs : s ∈ G d) (k : ℕ)
    (v : G (k • d)) :
    toLoc s v.val = toLoc s (s ^ k) * (Away.mk G hs k v.val v.property).val := by
  rw [Away.val_mk, Localization.mk_eq_mk']
  exact (IsLocalization.mk'_spec'_mk (M := Submonoid.powers s) (loc s) v.val (s ^ k)
    ⟨k, rfl⟩).symm

private theorem killed (s : A) (k : ℕ) (hk : 0 < k) (a : A) (ha : toLoc s a = 0) :
    ∃ l : ℕ, (s ^ k) ^ l * a = 0 := by
  obtain ⟨⟨_, l, rfl⟩, hl⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers s) (loc s) a).mp ha
  change s ^ l * a = 0 at hl
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left l hk)
  refine ⟨l, ?_⟩
  rw [← pow_mul, hm, add_comm, pow_add, mul_assoc, hl, mul_zero]

local instance chartScalars (s : A) : Algebra R (Away G s) :=
  ((fromZeroRingHom G _).comp (algebraMap R (G 0))).toAlgebra
local instance localizationScalars (s : A) : Algebra R (loc s) :=
  ((toLoc s).comp (algebraMap R A)).toAlgebra

private def ambient (R : Type) [CommRing R] [Algebra R A] (s : A) :
    A →ₐ[R] loc s where
  __ := toLoc s
  commutes' _ := rfl

private def includeChart (s : A) : Away G s →ₐ[R] loc s where
  __ := algebraMap (Away G s) (loc s)
  commutes' _ := rfl

variable {T : Type} [CommRing T] [Algebra R T] [Algebra T B] [IsScalarTower R T B]
    (H : ℕ → Submodule T B) [GradedAlgebra H]
    {s : A} {t : B} {d e : ℕ}

local instance testScalars (t : B) : Algebra R (Away H t) :=
  (((fromZeroRingHom H _).comp (algebraMap T (H 0))).comp (algebraMap R T)).toAlgebra

private def includeTest (t : B) : Away H t →ₐ[R] loc t where
  __ := algebraMap (Away H t) (loc t)
  commutes' r := congrArg (toLoc t) (IsScalarTower.algebraMap_apply R T B r).symm

/-- Positive homogeneous relations determine the unique chart map on
the full degree-zero localizations. The denominator on the source
chart is the image of the same linear form as on the target chart. -/
theorem existsUnique_actualPowerChartFromRelations
    (hs : s ∈ G d) (ht : t ∈ H e) (k l : ℕ) (hk : 0 < k)
    (x : ι → G (k • d)) (y : ι → H (l • e))
    (L : MvPolynomial ι R) (hL : L.IsHomogeneous 1)
    (hx : aeval (fun i => (x i).val) L = s ^ k)
    (hy : aeval (fun i => (y i).val) L = t ^ l)
    (hr : ∀ n : ℕ, 0 < n → ∀ p : MvPolynomial ι R, p.IsHomogeneous n →
      aeval (fun i => (x i).val) p = 0 → aeval (fun i => (y i).val) p = 0)
    (hgen : Function.Surjective (aeval (R := R)
      (fun i => Away.mk G hs k (x i).val (x i).property))) :
    ∃! f : Away G s →ₐ[R] Away H t, ∀ i,
      f (Away.mk G hs k (x i).val (x i).property) =
        Away.mk H ht l (y i).val (y i).property := by
  refine existsUnique_actualHomogeneousRatioMap L (fun i => (x i).val) (fun i => (y i).val)
    (ambient R s) (ambient R t) _ _ (includeChart G s) (includeTest (R := R) H t)
    (HomogeneousLocalization.val_injective _) hL ?_ ?_ ?_ ?_ hr hgen
  · rw [hx]
    exact fun i => fraction G s hs k (x i)
  · rw [hy]
    exact fun i => fraction H t ht l (y i)
  · rw [hx]
    exact killed s k hk
  · rw [hy, map_pow]
    exact (unitOfLoc t).pow l

end WP.AlgebraicGeometry.MarkedCurves
