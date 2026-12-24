import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.Algebra.Colimit.Module

/-! A homogeneous projective chart ring as the direct limit of its homogeneous components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open HomogeneousLocalization

namespace WP.AlgebraicGeometry

/-- The numerator degree for denominator exponent `n` and denominator degree `d`.
The original degree-one indexing specializes definitionally. -/
abbrev homogeneousAwayDegree (d n : ℕ) : ℕ := Nat.rec 0 (fun _ k => n + k) d

@[simp]
theorem homogeneousAwayDegree_eq (d n : ℕ) : homogeneousAwayDegree d n = n • d := by
  induction d with
  | zero => simp [homogeneousAwayDegree]
  | succ d ih =>
    change n + homogeneousAwayDegree d n = n • (d + 1)
    simp only [ih, nsmul_add, nsmul_one, Nat.cast_id, Nat.add_comm]

variable {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q]
  (G : ℕ → Submodule R Q) [GradedAlgebra G] {a : Q} {d : ℕ} (ha : a ∈ G d)

/-- The homogeneous transition maps multiply by the appropriate power of the chart denominator. -/
def homogeneousAwayTransitionOfDegree (n m : ℕ) (h : n ≤ m) : G (homogeneousAwayDegree d n) →ₗ[R] G (homogeneousAwayDegree d m) where
  toFun x := ⟨x.val * a ^ (m - n), by
    have hh := SetLike.mul_mem_graded x.property (SetLike.pow_mem_graded (m - n) ha)
    simpa only [homogeneousAwayDegree_eq, ← add_nsmul, Nat.add_sub_of_le h] using hh⟩
  map_add' x y := Subtype.ext (add_mul x.val y.val (a ^ (m - n)))
  map_smul' r x := Subtype.ext (smul_mul_assoc r x.val (a ^ (m - n)))

instance homogeneousAwayDirectedSystemOfDegree : DirectedSystem (fun n => G (homogeneousAwayDegree d n)) (fun i j h => homogeneousAwayTransitionOfDegree G ha i j h) where
  map_self {_} x := Subtype.ext (by simp [homogeneousAwayTransitionOfDegree])
  map_map {k j i} hij hjk x := by
    apply Subtype.ext
    change x.val * a ^ (j - i) * a ^ (k - j) = x.val * a ^ (k - i)
    rw [mul_assoc, ← pow_add]
    congr 2
    omega

local instance awayCoefficientAlgebra : Algebra R (Away G a) :=
  ((fromZeroRingHom G _).comp (algebraMap R (G 0))).toAlgebra

/-- Each numerator of degree n times the denominator degree gives the homogeneous fraction with denominator a^n. -/
def homogeneousAwayNumeratorOfDegree (n : ℕ) : G (homogeneousAwayDegree d n) →ₗ[R] Away G a where
  toFun x := Away.mk G ha n x.val (by simpa only [homogeneousAwayDegree_eq] using x.property)
  map_add' x y := by
    apply HomogeneousLocalization.val_injective
    simp only [Away.val_mk, HomogeneousLocalization.val_add, Submodule.coe_add, Localization.add_mk_self]
  map_smul' r x := by
    apply HomogeneousLocalization.val_injective
    simp only [RingHom.id_apply, Submodule.coe_smul, Algebra.smul_def, Away.val_mk,
      HomogeneousLocalization.val_mul, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
      fromZeroRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, HomogeneousLocalization.val_mk,
      Localization.mk_mul]
    congr 1
    change _ = (1 : Submonoid.powers a) * _
    rw [one_mul]

/-- The degree-zero numerators are the coefficients of the homogeneous chart. -/
theorem homogeneousAwayNumeratorOfDegree_zero (x : G 0) :
    homogeneousAwayNumeratorOfDegree G ha 0 (⟨x.val, by simp [x.property]⟩ : G (homogeneousAwayDegree d 0)) = fromZeroRingHom G (Submonoid.powers a) x := by
  apply HomogeneousLocalization.val_injective
  change (Away.mk G ha 0 x.val _).val = _
  simp [Away.val_mk, fromZeroRingHom]

theorem homogeneousAwayNumeratorOfDegree_transition {n m : ℕ} (h : n ≤ m) (x : G (homogeneousAwayDegree d n)) :
    homogeneousAwayNumeratorOfDegree G ha m (homogeneousAwayTransitionOfDegree G ha n m h x) =
      homogeneousAwayNumeratorOfDegree G ha n x := by
  apply HomogeneousLocalization.val_injective
  change (Away.mk G ha m (x.val * a ^ (m - n)) _).val = (Away.mk G ha n x.val _).val
  simp only [Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul]
  change a ^ n * (x.val * a ^ (m - n)) = a ^ m * x.val
  calc
    _ = (a ^ n * a ^ (m - n)) * x.val := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le h]

private def directLimitToHomogeneousAway : Module.DirectLimit (fun n => G (homogeneousAwayDegree d n)) (homogeneousAwayTransitionOfDegree G ha) →ₗ[R] Away G a :=
  Module.DirectLimit.lift R ℕ (fun n => G (homogeneousAwayDegree d n)) (homogeneousAwayTransitionOfDegree G ha) (homogeneousAwayNumeratorOfDegree G ha)
    (fun _ _ h x => homogeneousAwayNumeratorOfDegree_transition G ha h x)

private theorem directLimitToHomogeneousAway_eq_zero {z : Module.DirectLimit (fun n => G (homogeneousAwayDegree d n)) (homogeneousAwayTransitionOfDegree G ha)}
    (hz : directLimitToHomogeneousAway G ha z = 0) : z = 0 := by
  obtain ⟨n, x, rfl⟩ := Module.DirectLimit.exists_of z
  rw [directLimitToHomogeneousAway, Module.DirectLimit.lift_of] at hz
  have h := congrArg (HomogeneousLocalization.val (𝒜 := G)) hz
  change (Away.mk G ha n x.val _).val = _ at h
  rw [HomogeneousLocalization.val_zero, Away.val_mk, ← Localization.mk_zero (1 : Submonoid.powers a),
    Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := h
  have hle : n ≤ n + k := Nat.le_add_right n k
  have hk' : homogeneousAwayTransitionOfDegree G ha n (n + k) hle x = 0 := by
    apply Subtype.ext
    change x.val * a ^ (n + k - n) = 0
    simpa [Nat.add_sub_cancel_left, mul_comm] using hk
  rw [← Module.DirectLimit.of_f (hij := hle), hk', map_zero]

private theorem directLimitToHomogeneousAway_injective : Function.Injective (directLimitToHomogeneousAway G ha) := by
  intro x y h
  apply sub_eq_zero.mp
  apply directLimitToHomogeneousAway_eq_zero G ha
  rw [map_sub, h, sub_self]

private theorem directLimitToHomogeneousAway_surjective : Function.Surjective (directLimitToHomogeneousAway G ha) := by
  intro z
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective G ha z
  have h : x ∈ G (homogeneousAwayDegree d n) := by simpa only [homogeneousAwayDegree_eq] using hx
  refine ⟨Module.DirectLimit.of R ℕ (fun i => G (homogeneousAwayDegree d i)) (homogeneousAwayTransitionOfDegree G ha) n ⟨x, h⟩, ?_⟩
  rw [directLimitToHomogeneousAway, Module.DirectLimit.lift_of]
  rfl

/-- The actual homogeneous localization is the direct limit along multiplication by the homogeneous denominator. -/
def homogeneousAwayDirectLimitEquivOfDegree :
    Module.DirectLimit (fun n => G (homogeneousAwayDegree d n)) (homogeneousAwayTransitionOfDegree G ha) ≃ₗ[R] Away G a :=
  LinearEquiv.ofBijective (directLimitToHomogeneousAway G ha)
    ⟨directLimitToHomogeneousAway_injective G ha, directLimitToHomogeneousAway_surjective G ha⟩

/-- The direct limit class of a homogeneous numerator has the designated homogeneous fraction. -/
theorem homogeneousAwayDirectLimitEquivOfDegree_of (n : ℕ) (x : G (homogeneousAwayDegree d n)) :
    homogeneousAwayDirectLimitEquivOfDegree G ha (Module.DirectLimit.of R ℕ (fun i => G (homogeneousAwayDegree d i))
      (homogeneousAwayTransitionOfDegree G ha) n x) = homogeneousAwayNumeratorOfDegree G ha n x := by
  change directLimitToHomogeneousAway G ha _ = _
  rw [directLimitToHomogeneousAway, Module.DirectLimit.lift_of]

section DegreeOne

variable (ha : a ∈ G 1)

/-- Degree-one transition along the original indexing. -/
def homogeneousAwayTransition (n m : ℕ) (h : n ≤ m) : G n →ₗ[R] G m :=
  homogeneousAwayTransitionOfDegree G ha n m h

instance homogeneousAwayDirectedSystem : DirectedSystem (fun n => G n) (fun i j h => homogeneousAwayTransition G ha i j h) :=
  homogeneousAwayDirectedSystemOfDegree G ha

/-- A numerator over a degree-one denominator in the original indexing. -/
def homogeneousAwayNumerator (n : ℕ) : G n →ₗ[R] Away G a :=
  homogeneousAwayNumeratorOfDegree G ha n

/-- The degree-zero numerators are the coefficients of the homogeneous chart. -/
theorem homogeneousAwayNumerator_zero (x : G 0) :
    homogeneousAwayNumerator G ha 0 x = fromZeroRingHom G (Submonoid.powers a) x :=
  homogeneousAwayNumeratorOfDegree_zero G ha x

theorem homogeneousAwayNumerator_transition {n m : ℕ} (h : n ≤ m) (x : G n) :
    homogeneousAwayNumerator G ha m (homogeneousAwayTransition G ha n m h x) =
      homogeneousAwayNumerator G ha n x :=
  homogeneousAwayNumeratorOfDegree_transition G ha h x

/-- The degree-one chart as the direct limit along the original indexing. -/
def homogeneousAwayDirectLimitEquiv :
    Module.DirectLimit (fun n => G n) (homogeneousAwayTransition G ha) ≃ₗ[R] Away G a :=
  homogeneousAwayDirectLimitEquivOfDegree G ha

/-- The original degree-one fraction readout on the direct limit. -/
theorem homogeneousAwayDirectLimitEquiv_of (n : ℕ) (x : G n) :
    homogeneousAwayDirectLimitEquiv G ha (Module.DirectLimit.of R ℕ (fun i => G i)
      (homogeneousAwayTransition G ha) n x) = homogeneousAwayNumerator G ha n x :=
  homogeneousAwayDirectLimitEquivOfDegree_of G ha n x

end DegreeOne

end WP.AlgebraicGeometry
