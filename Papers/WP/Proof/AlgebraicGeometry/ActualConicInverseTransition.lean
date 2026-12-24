import Papers.WP.Proof.AlgebraicGeometry.ActualConicMarkedCoordinateLift

/-! Coordinate transitions on the original projective conic over arbitrary rings. -/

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

def branch (b : Bool) : P := if b then outerY ℂ else innerX ℂ

def node (φ : P →+* R) := Spec.map (CommRingCat.ofHom φ) ≫ Z

def infinity (b : Bool) (ψ : P →+* R) := Spec.map (CommRingCat.ofHom ψ) ≫ W b

private theorem ring_square {A B : Type} [CommRing A] [CommRing B]
    (φ : P →+* R) (e : A →+* P) (k : A →+* B) (u : Spec (CommRingCat.of R) ⟶
      Spec (CommRingCat.of B)) (h : u ≫ Spec.map (CommRingCat.ofHom k) =
      Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom e)) (a : A) :
    (Spec.preimage u).hom (k a) = φ (e a) := by
  rw [← Spec.map_preimage u, ← Spec.map_comp, ← Spec.map_comp] at h
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) a

/-- The inverse transition is valid over the original base with no restriction
on t, including the node and all square-zero thickenings. -/
theorem inverse_transition (b : Bool) (φ ψ : P →+* R)
    (h : node φ = infinity b ψ) : φ (branch b) * ψ X = 1 := by
  let f := Spec.map (CommRingCat.ofHom ψ) ≫
    Spec.map (CommRingCat.ofHom (familyInfinityEquiv ℂ b).toRingHom)
  let g := Spec.map (CommRingCat.ofHom φ) ≫
    Spec.map (CommRingCat.ofHom (chartAffineEquiv ℂ).toRingHom)
  have hw : f ≫ Proj.awayι (grading ℂ) (variableClass ℂ (activeIndex b))
      (variableClass_degree_one ℂ _) Nat.zero_lt_one =
      g ≫ Proj.awayι (grading ℂ) (variableClass ℂ 2)
        (variableClass_degree_one ℂ 2) Nat.zero_lt_one := by
    unfold f g
    rw [Category.assoc, Category.assoc]
    exact h.symm
  let u := pullback.lift f g hw ≫
    (Proj.pullbackAwayιIso (grading ℂ) (variableClass_degree_one ℂ (activeIndex b))
      Nat.zero_lt_one (variableClass_degree_one ℂ 2) Nat.zero_lt_one rfl).hom
  have hf : u ≫ Spec.map (CommRingCat.ofHom (productFromInfinity ℂ b)) = f := by
    simp only [u, Category.assoc, productFromInfinity,
      Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left, pullback.lift_fst]
  have hg : u ≫ Spec.map (CommRingCat.ofHom (productFromZ ℂ b)) = g := by
    simp only [u, Category.assoc, productFromZ,
      Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right, pullback.lift_snd]
  have h₁ := ring_square ψ (familyInfinityEquiv ℂ b).toRingHom _ u hf
    (familyInfinityCoordinate ℂ b 2)
  have h₂ := ring_square φ (chartAffineEquiv ℂ).toRingHom _ u hg
    (chartCoordinate ℂ (activeIndex b))
  have he := congrArg (Spec.preimage u).hom (product_inverse_coordinates ℂ b)
  rw [map_mul, map_one, h₁, h₂, mul_comm] at he
  have hx : (familyInfinityEquiv ℂ b).toRingHom (familyInfinityCoordinate ℂ b 2) = X :=
    familyInfinityEquiv_z ℂ b
  have hy : (chartAffineEquiv ℂ).toRingHom (chartCoordinate ℂ (activeIndex b)) = branch b := by
    cases b
    · exact chartAffineEquiv_x ℂ
    exact chartAffineEquiv_y ℂ
  rw [hx, hy] at he
  exact he

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
