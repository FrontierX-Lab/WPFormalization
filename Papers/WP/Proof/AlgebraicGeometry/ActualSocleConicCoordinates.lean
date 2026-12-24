import Papers.WP.Proof.AlgebraicGeometry.ActualSocleOverlapGenerators

/-! Affine chart coordinates and equations of the original closed conic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

open SocleCover
open WP.Geometry WP.Geometry.NodeAlgebra WP.Geometry.ProjectiveZeroFiber
open WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveSmoothingSections
open WP.Geometry.ProjectiveMarkedSmoothing
open scoped WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing

variable {X X₀ T S : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
local notation "SB" => Spec (CommRingCat.of B)
local notation "SA" => Spec (CommRingCat.of A)

variable [Algebra A B]

local notation "ι" => algebraMap A B
variable {e : A} {x y : B}
local notation "δ" => ι e
local notation "P" => Polynomial (Polynomial ℂ)
local notation "L" => Spec (CommRingCat.of P)

variable {H D : Type} [CommRing H] [CommRing D] [Algebra A H] [Algebra A D]
local notation "κ" => algebraMap A D
local notation "η" => algebraMap A H

local notation "Q" => ProjectiveSmoothing.structureMorphism ℂ
local notation "Z" => familyZEmbedding ℂ
local notation "W" => familyInfinityEmbedding ℂ
local notation "SC" => Spec (CommRingCat.of (closed e))
local notation "SCB" => Spec (CommRingCat.of (closed δ))
local notation "SD" => Spec (CommRingCat.of D)

variable (σ : ℂ →+* A) {t : A}

private theorem closed_base :
    cutProjection B e ≫ cut e ≫ parameterPoint σ t =
      Spec.map (CommRingCat.ofHom
        (atBase ((algebraMap A (closed δ)).comp σ) (algebraMap A (closed δ) t))) := by
  rw [← Category.assoc, ← (cut_square B e).w, ← base_restrict]
  rw [cut, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
  rfl

theorem center_coordinates (u : SCB ⟶ L)
    (hu : IsPullback u (cutProjection B e) (Z ≫ Q) (cut e ≫ parameterPoint σ t)) :
    ∃ x y : B, Generates A δ x y ∧ δ ∣ x * y - ι t ∧
      u ≫ Z = cut δ ≫ centerMap σ x y := by
  let φ := (Spec.preimage u).hom
  have hr : Spec.map (CommRingCat.ofHom φ) = u := Spec.map_preimage u
  have hv := hu.w
  rw [closed_base, ← hr, ← Category.assoc] at hv
  obtain ⟨hp, hxy⟩ := read_node _ _ φ hv
  obtain ⟨x, hx⟩ := reduce_surjective δ (φ (innerX ℂ))
  obtain ⟨y, hy⟩ := reduce_surjective δ (φ (outerY ℂ))
  rw [← hx, ← hy] at hp hxy
  refine ⟨x, y, ?_, ?_, ?_⟩
  · rw [hp] at hr
    apply pair_generates (u := Z ≫ Q) (v := cut e ≫ parameterPoint σ t) σ
    rwa [hr]
  · apply reduce_eq.mp
    rw [map_mul]
    exact hxy
  rw [centerMap, cut, ← hr]
  change node φ = Spec.map (CommRingCat.ofHom (reduce δ)) ≫ node _
  rw [node_restrict, hp]
  rfl

theorem infinity_coordinates (b : Bool) (u : SCB ⟶ L)
    (hu : IsPullback u (cutProjection B e) (W b ≫ Q) (cut e ≫ parameterPoint σ t)) :
    ∃ p : B, Generates A δ (ι t) p ∧ u ≫ W b = cut δ ≫ infinityMap σ b t p := by
  let φ := (Spec.preimage u).hom
  have hr : Spec.map (CommRingCat.ofHom φ) = u := Spec.map_preimage u
  have hv := hu.w
  rw [closed_base, ← hr, ← Category.assoc] at hv
  have hp := read_infinity _ _ b φ hv
  obtain ⟨p, h⟩ := reduce_surjective δ (φ (Polynomial.X : P))
  rw [← h] at hp
  refine ⟨p, ?_, ?_⟩
  · rw [hp] at hr
    apply pair_generates (u := W b ≫ Q) (v := cut e ≫ parameterPoint σ t) σ
    rw [← hr] at hu
    exact hu
  rw [infinityMap, cut, ← hr]
  change infinity b φ = Spec.map (CommRingCat.ofHom (reduce δ)) ≫ infinity b _
  rw [infinity_restrict, hp]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
