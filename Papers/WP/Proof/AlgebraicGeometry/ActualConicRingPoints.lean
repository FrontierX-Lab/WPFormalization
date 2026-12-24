import Papers.WP.Proof.AlgebraicGeometry.ActualConicTransitionGluing

/-! Explicit ring-valued points of the three charts and their transition rule. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing WP.Geometry.NodeAlgebra
open WP.Geometry.ProjectiveMarkedSmoothing
open scoped WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

variable {R : Type} [CommRing R]
local notation "P" => Polynomial (Polynomial ℂ)
local notation "L" => Spec (CommRingCat.of P)
local notation "Q" => ProjectiveSmoothing.structureMorphism ℂ
local notation "Z" => familyZEmbedding ℂ
local notation "W" => familyInfinityEmbedding ℂ
local notation "X" => (Polynomial.X : P)

open ProjectiveSmoothingSections
local notation "C" => Polynomial.C
local notation "X₀" => (Polynomial.X : Polynomial ℂ)
variable {S : Type} [CommRing S]

variable (σ : ℂ →+* R) (x y t : R)

/-- The actual parameter-ring evaluation. -/
def atBase : Polynomial ℂ →+* R := Polynomial.eval₂RingHom σ t

/-- The two coordinates, in the order in which the conic chart is presented. -/
def pair : P →+* R := Polynomial.eval₂RingHom (atBase σ x) y

@[simp] theorem atBase_const (r : ℂ) : atBase σ t (C r) = σ r := Polynomial.eval₂_C _ _
@[simp] theorem atBase_var : atBase σ t X₀ = t := Polynomial.eval₂_X _ _

@[simp] theorem pair_coeff (r : Polynomial ℂ) : pair σ x y (C r) = atBase σ x r :=
  Polynomial.eval₂_C _ _

@[simp] theorem pair_x : pair σ x y (innerX ℂ) = x := by
  rw [innerX, pair_coeff, atBase_var]

@[simp] theorem pair_y : pair σ x y (outerY ℂ) = y := Polynomial.eval₂_X _ _

theorem pair_ext {f g : P →+* R} (h : ∀ r : ℂ, f (C (C r)) = g (C (C r)))
    (hx : f (innerX ℂ) = g (innerX ℂ)) (hy : f (outerY ℂ) = g (outerY ℂ)) : f = g := by
  apply Polynomial.ringHom_ext' _ hy
  exact Polynomial.ringHom_ext h hx

theorem pair_comp (f : R →+* S) :
    f.comp (pair σ x y) = pair (f.comp σ) (f x) (f y) := by
  apply pair_ext
  · intro r
    simp
  · simp
  simp

theorem node_over (h : x * y = t) :
    node (pair σ x y) ≫ Q = Spec.map (CommRingCat.ofHom (atBase σ t)) := by
  rw [node, Category.assoc, familyZEmbedding_base, NodeSmoothing.smoothingMorphism,
    ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (pair σ x y).comp (NodeSmoothing.parameterMap ℂ).toRingHom = atBase σ t
  apply Polynomial.ringHom_ext
  · intro c
    change pair σ x y ((NodeSmoothing.parameterMap ℂ) (C c)) = _
    rw [NodeSmoothing.parameterMap, Polynomial.aeval_C]
    change pair σ x y (C (C c)) = _
    rw [pair_coeff, atBase_const, atBase_const]
  change pair σ x y ((NodeSmoothing.parameterMap ℂ) X₀) = _
  rw [NodeSmoothing.parameterMap_X, map_mul, pair_x, pair_y, atBase_var, h]

theorem infinity_over (b : Bool) :
    infinity b (pair σ t x) ≫ Q = Spec.map (CommRingCat.ofHom (atBase σ t)) := by
  rw [infinity, Category.assoc, familyInfinityEmbedding_base, ProjectiveInfinityZero.polynomialBase,
    ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (pair_coeff σ t x)

/-- The original three maps are the evaluations attached to pairs of elements. -/
theorem node_restrict (f : R →+* S) :
    Spec.map (CommRingCat.ofHom f) ≫ node (pair σ x y) =
      node (pair (f.comp σ) (f x) (f y)) := by
  rw [node, node, ← Category.assoc, ← Spec.map_comp, ← pair_comp]
  rfl

theorem infinity_restrict (b : Bool) (f : R →+* S) :
    Spec.map (CommRingCat.ofHom f) ≫ infinity b (pair σ t x) =
      infinity b (pair (f.comp σ) (f t) (f x)) := by
  rw [infinity, infinity, ← Category.assoc, ← Spec.map_comp, ← pair_comp]
  rfl

theorem glue_rule (b : Bool) (p : R) (h : x * y = t) :
    node (pair σ x y) = infinity b (pair σ t p) ↔ (if b then y else x) * p = 1 := by
  rw [transition_iff _ _ _ (by rw [node_over _ _ _ _ h, infinity_over])]
  cases b
  · change pair σ x y (innerX ℂ) * pair σ t p (outerY ℂ) = 1 ↔ x * p = 1
    rw [pair_x, pair_y]
  change pair σ x y (outerY ℂ) * pair σ t p (outerY ℂ) = 1 ↔ y * p = 1
  rw [pair_y, pair_y]

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
