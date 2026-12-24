import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerIdempotent
import Papers.WP.Proof.AlgebraicGeometry.ActualSpecAlgebraPointsNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualPowerRingHomImageTests
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Joint detection on the chosen homogeneous pieces over a parameter algebra. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

universe w

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

variable {R D : Type} [CommRing R] [CommRing D] [Algebra R D] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "grade" => actualStableLogarithmicSectionAlgebra_grade_arbitraryBase
local notation "t" => Spec.algebraMap R D
local notation "G" => cartesianStableFamily F t

@[elab_without_expected_type]
private theorem relationOnFamilies {D T : Type} [CommRing D] [CommRing T]
    (A : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n)
    (B : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
    (k : D →+* T)
    (j : B ≅ cartesianStableFamily A (Spec.map (CommRingCat.ofHom k)))
    (q : ringOf F →+* ringOf A) (p : ringOf F →+* ringOf B)
    (sq : (pull A (Spec.map (CommRingCat.ofHom k))).comp q = (forward j).comp p)
    {r : ℕ} (u : Fin r → ringOf F) (c : Fin r → D)
    (h : pull A (Spec.map (CommRingCat.ofHom k)) (∑ i, c i • q (u i)) = 0) :
    (∑ i, k (c i) • p (u i)) = 0 := by
  apply forward_injective j
  rw [map_zero, map_sum]
  rw [map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  have hi := RingHom.congr_fun sq (u i)
  rw [RingHom.comp_apply, RingHom.comp_apply] at hi
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, pull_algebraMap A k (c i),
    forward_commutes j (k (c i)), hi]

section Specialization

variable {T : Type} [CommRing T] [Algebra R T] (ρ : D →ₐ[R] T)

local notation "b" => Spec.map (CommRingCat.ofHom ρ.toRingHom)
local notation "l" => Spec.algebraMap R T
local notation "e" => cartesianStableFamilyDirectToIterated F t b l (actualSpecMap_algHom_over ρ)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1500000 in
-- The two choices of frames are compared along the actual iterated Cartesian isomorphism.
private theorem compareTest :
    (pull G b).comp (pull F t) = (forward e).comp (pull F l) := by
  let : Algebra D T := ρ.toRingHom.toAlgebra
  let : IsScalarTower R D T := IsScalarTower.of_algebraMap_eq fun r => (ρ.commutes r).symm
  exact pull_comp (S := D) (T := T) F (actualSpecMap_algHom_over ρ)

private theorem specializeRelation {r : ℕ} (u : Fin r → ringOf F) (c : Fin r → D)
    (h : pull G b (∑ i, c i • pull F t (u i)) = 0) :
    (∑ i, ρ (c i) • pull F l (u i)) = 0 := by
  have step := relationOnFamilies F G (cartesianStableFamily F l) ρ.toRingHom e
    (pull F t) (pull F l) (compareTest F ρ) u c
  exact step h

end Specialization

private theorem mappedProjection {r : ℕ} (E : Matrix (Fin r) (Fin r) R)
    (c : Fin r → D) {T : Type} [CommRing T] [Algebra R T] (ρ : D →ₐ[R] T) (i : Fin r) :
    ρ ((E.map (algebraMap R D)).mulVec c i) =
      (E.map (algebraMap R T)).mulVec (fun j => ρ (c j)) i := by
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.map_apply, map_sum, map_mul, ρ.commutes]

@[elab_without_expected_type]
private theorem inSpan {A : Type} [CommRing A]
    (U : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n)
    {r : ℕ} (v : Fin r → ringOf U) (a : ringOf U)
    (ha : a ∈ Submodule.span A (Set.range v)) :
    ∃ c : Fin r → A, (∑ i, c i • v i) = a :=
  (Submodule.mem_span_range_iff_exists_fun A (M := ringOf U) (v := v)).mp ha

/-- The projective presentation gives joint detection without choosing free bases.
Both the parameter algebra and the family of tests may depend on the chosen degree. -/
theorem exists_actualStablePowerTest_uniformJointDetection_of_presentations
    (m : ℕ) (hF : ActualStablePowerPresentations F m) :
    ∀ d, m ≤ d → ∀ (A : Type) [CommRing A] [Algebra R A]
      (Y : ∀ (T : Type) [CommRing T] [Algebra R T], Type w)
      (ρ : ∀ (T : Type) [CommRing T] [Algebra R T], Y T → (A →ₐ[R] T)),
      (∀ a, (∀ (T : Type) [CommRing T] [Algebra R T] (x : Y T), ρ T x a = 0) → a = 0) →
      let H := cartesianStableFamily F (Spec.algebraMap R A)
      ∀ a ∈ grade H (frames H) d,
        (∀ (T : Type) [CommRing T] [Algebra R T] (x : Y T),
          pull H (Spec.map (CommRingCat.ofHom (ρ T x).toRingHom)) a = 0) → a = 0 := by
  intro d hd A _ _ Y ρ hj
  dsimp only
  intro a ha h
  obtain ⟨r, u, E, hE⟩ := hF d hd
  have hs : a ∈ Submodule.span A (Set.range fun i => pull F (Spec.algebraMap R A) (u i)) := by
    rw [(hE.2.2.2 A).1]
    exact ha
  obtain ⟨c, hc⟩ := inSpan (cartesianStableFamily F (Spec.algebraMap R A))
    (fun i => pull F (Spec.algebraMap R A) (u i)) a hs
  subst a
  refine ((hE.2.2.2 A).2 c).mpr ?_
  funext i
  apply hj
  intro T _ _ x
  have hz := h T x
  have hs' := specializeRelation F (ρ T x) u c hz
  have he := ((hE.2.2.2 T).2 (fun j => ρ T x (c j))).mp hs'
  exact (mappedProjection E c (ρ T x) i).trans (congrFun he i)

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
