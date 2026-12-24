import Papers.WP.Proof.AlgebraicGeometry.ActualConicContractionProper
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationPrimitiveColumn
import Papers.WP.Proof.AlgebraicGeometry.TwoOpenPushoutCartesian
import Papers.WP.Proof.AlgebraicGeometry.TwoOpenPushoutOverlap
import Mathlib.Basic.Complex.Basic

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

abbrev axis (R : Type) [CommRing R] := Spec.map (CommRingCat.ofHom (C : R →+* Polynomial R))
abbrev value (x : R) : B ⟶ A := Spec.map (CommRingCat.ofHom (evalRingHom x))

theorem value_base (x : R) : value x ≫ axis R = 𝟙 B := by
  rw [value, axis, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun _ => eval_C)

def translate (x : R) : A ≅ A :=
  Scheme.Spec.mapIso (algEquivAevalXAddC x).toRingEquiv.toCommRingCatIso.op

theorem translate_base (x : R) : (translate x).hom ≫ axis R = axis R := by
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (C : R →+* R[X])) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (algEquivAevalXAddC x).commutes)

theorem translate_value (x y : R) : value x ≫ (translate y).hom = value (x + y) := by
  change Spec.map (CommRingCat.ofHom (evalRingHom x)) ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    change eval x ((algEquivAevalXAddC y) (C r)) = eval (x + y) (C r)
    simp [algEquivAevalXAddC_apply]
  change eval x ((algEquivAevalXAddC y) X) = eval (x + y) X
  simp [algEquivAevalXAddC_apply]

theorem value_of_section (t : B ⟶ A) (ht : t ≫ axis R = 𝟙 B) :
    ∃ x : R, t = value x := by
  let f := (Spec.preimage t).hom
  have hf : Spec.map (CommRingCat.ofHom f) = t := Spec.map_preimage _
  rw [← hf, axis, ← Spec.map_comp, ← Spec.map_id] at ht
  refine ⟨f X, ?_⟩
  rw [← hf]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    change f (C r) = eval (f X) (C r)
    rw [eval_C]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective ht)) r
  exact eval_X.symm

theorem value_apart (x y : R) (hu : IsUnit (x - y)) (a b : B) : value x a ≠ value y b := by
  have h : X - C y ∈ (value y b).asIdeal := by
    change eval y (X - C y) ∈ b.asIdeal
    simp
  intro e
  rw [← e] at h
  change eval x (X - C y) ∈ a.asIdeal at h
  rw [eval_sub, eval_X, eval_C] at h
  exact a.asIdeal.notMem_of_isUnit hu h

theorem value_zero_iff (z : A) : X ∈ z.asIdeal ↔ z ∈ Set.range (value (0 : R)) := by
  constructor
  · intro h
    refine ⟨axis R z, ?_⟩
    apply PrimeSpectrum.ext
    ext p
    change C (eval 0 p) ∈ z.asIdeal ↔ p ∈ z.asIdeal
    have hp : p - C (eval 0 p) ∈ z.asIdeal := by
      apply z.asIdeal.mem_of_dvd _ h
      rw [← sub_zero (X : R[X]), ← map_zero C, dvd_iff_isRoot]
      simp [IsRoot]
    exact ⟨fun hm => (sub_add_cancel p _ : _ = p) ▸ z.asIdeal.add_mem hp hm,
      fun hm => (sub_sub_cancel p (C (eval 0 p))) ▸ z.asIdeal.sub_mem hm hp⟩
  rintro ⟨x, rfl⟩
  change eval 0 X ∈ x.asIdeal
  simp

theorem lift_local [IsLocalRing R] (j : S ⟶ T) [IsOpenImmersion j] (s : B ⟶ T)
    (h : s (IsLocalRing.closedPoint R) ∈ Set.range j) : ∃ v : B ⟶ S, v ≫ j = s := by
  have ht : s ⁻¹ᵁ j.opensRange = ⊤ := (IsLocalRing.closedPoint_mem_iff (R := R) _).mp h
  have hs : Set.range s ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact (show x ∈ s ⁻¹ᵁ j.opensRange by rw [ht]; trivial)
  exact ⟨IsOpenImmersion.lift j s hs, IsOpenImmersion.lift_fac _ _ _⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree
