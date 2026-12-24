import Papers.WP.Proof.AlgebraicGeometry.ActualValuedOriginalLine

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

open RelativeP1 NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
variable (R : Type) [CommRing R] [IsDomain R] [ValuationRing R]
    {K I : Type} [Field K] [Algebra R K] [IsFractionRing R K] [Finite I]
local notation "φ" => algebraMap R K

/-- Choose coordinates on the original line so that all finite sections are integral.
For at least two finite marks we can arrange that zero and one occur. -/
theorem integral_coordinates (x : I → K) (hx : Function.Injective x) :
    ∃ (y : I → R) (a b : K), a ≠ 0 ∧ Function.Injective y ∧
      (∀ i, φ (y i) = a * x i + b) ∧
      (Nontrivial I → ∃ i j, y i = 0 ∧ y j = 1) := by
  classical
  cases subsingleton_or_nontrivial I with
  | inl h =>
    cases isEmpty_or_nonempty I with
    | inl he =>
      exact ⟨fun _ => 0, 1, 0, one_ne_zero, Function.injective_of_subsingleton _,
        fun i => isEmptyElim i, fun h => (not_nontrivial_iff_subsingleton.mpr ‹_› h).elim⟩
    | inr he =>
      obtain ⟨j⟩ := he
      refine ⟨fun _ => 0, 1, -x j, one_ne_zero, Function.injective_of_subsingleton _,
        fun i => ?_, fun h => (not_nontrivial_iff_subsingleton.mpr ‹_› h).elim⟩
      rw [Subsingleton.elim i j, map_zero, one_mul, add_neg_cancel]
  | inr h =>
    obtain ⟨j, i, hji⟩ := exists_pair_ne I
    let z (t : I) := x t - x i
    obtain ⟨k, y, hk, hy, hy'⟩ :=
      actualValuationColumn_normalize R z j (sub_ne_zero.mpr (hx.ne hji))
    have h₀ : y i = 0 := by
      apply IsFractionRing.injective R K
      apply mul_right_cancel₀ hk
      rw [hy', map_zero, zero_mul]
      exact sub_self _
    refine ⟨y, (z k)⁻¹, -(z k)⁻¹ * x i, inv_ne_zero hk, ?_, ?_, fun _ => ⟨i, k, h₀, hy⟩⟩
    · intro l r hlr
      apply hx
      have e : x l - x i = x r - x i :=
        (hy' l).symm.trans ((congrArg (fun v => φ v * z k) hlr).trans (hy' r))
      exact sub_left_injective e
    intro l
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, ← show φ (y l) * z k = x l - x i from hy' l,
      mul_comm (φ (y l)), ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

variable [Algebra ℂ R]

/-- A proper flat nodal model of the original projective line over the fraction
field with arbitrary distinct ordered finite points and infinity. -/
theorem extend_points (ρ : ℂ[X] →+* R) (x : I → K) (hx : Function.Injective x) :
    ∃ (y : I → R) (D : Model ρ y) (u : projectiveLine K ⟶ D.src),
      IsPullback u (lineStructureMorphism K) D.projection (Spec.algebraMap R K) ∧
      (∀ i, labelled x i ≫ u = Spec.algebraMap R K ≫ D.marks i) ∧
      (Nontrivial I → ∃ i j, y i = 0 ∧ y j = 1) := by
  obtain ⟨y, a, b, ha, hy, h, h01⟩ := integral_coordinates R x hx
  obtain ⟨D⟩ := model_exists ρ y hy
  obtain ⟨v, _, hv, hm⟩ := D.generic (φ) (IsFractionRing.injective R K)
  let σ := (φ).comp ρ
  let e := (lineAffineIso K a b ha).trans (absolute σ).symm
  have he : e.hom ≫ toBase ℂ K σ = lineStructureMorphism K := by
    rw [← absolute_ground, ← Category.assoc]
    have h' : e.hom ≫ (absolute σ).hom = (lineAffineIso K a b ha).hom := by
      rw [show e = _ from rfl, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    rw [h']
    exact lineAffineMorphism_ground K a b ha
  refine ⟨y, D, e.hom ≫ v, ?_, fun i => ?_, h01⟩
  · exact hv.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by
        rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← he, Iso.inv_hom_id_assoc])
      (by simp) (by simp)
  have h' : labelled x i ≫ e.hom = points K σ (φ ∘ y) i := by
    apply (cancel_mono (absolute σ).hom).mp
    rw [absolute_points, Category.assoc]
    change labelled x i ≫ ((lineAffineIso K a b ha).hom ≫ (absolute σ).inv) ≫
      (absolute σ).hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, affine_relabel]
    exact congrArg (fun r => labelled r i) (funext h).symm
  rw [← Category.assoc, h']
  exact hm i

end WP.AlgebraicGeometry.MarkedCurves.SepTree
