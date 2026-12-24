import Papers.WP.Proof.AlgebraicGeometry.ActualConicRingPoints

/-! Reading coordinates and all four ordered sections in the original conic. -/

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

variable (σ : ℂ →+* R) (t : R)

theorem node_injective : Function.Injective (node (R := R)) := by
  intro f g h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (Z)).mp h))

theorem infinity_injective (b : Bool) : Function.Injective (infinity (R := R) b) := by
  intro f g h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (W b)).mp h))

theorem read_node (φ : P →+* R)
    (h : node φ ≫ Q = Spec.map (CommRingCat.ofHom (atBase σ t))) :
    φ = pair σ (φ (innerX ℂ)) (φ (outerY ℂ)) ∧ φ (innerX ℂ) * φ (outerY ℂ) = t := by
  rw [node, Category.assoc, familyZEmbedding_base, NodeSmoothing.smoothingMorphism,
    ← Spec.map_comp] at h
  have he : φ.comp (NodeSmoothing.parameterMap ℂ).toRingHom = atBase σ t :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  constructor
  · apply pair_ext
    · intro r
      have hr : φ ((NodeSmoothing.parameterMap ℂ) (C r)) = atBase σ t (C r) :=
        RingHom.congr_fun he _
      rw [NodeSmoothing.parameterMap, Polynomial.aeval_C, atBase_const] at hr
      rw [pair_coeff, atBase_const]
      exact hr
    · rw [pair_x]
    rw [pair_y]
  have hx : φ ((NodeSmoothing.parameterMap ℂ) X₀) = atBase σ t X₀ := RingHom.congr_fun he _
  rwa [NodeSmoothing.parameterMap_X, map_mul, atBase_var] at hx

theorem read_infinity (b : Bool) (φ : P →+* R)
    (h : infinity b φ ≫ Q = Spec.map (CommRingCat.ofHom (atBase σ t))) :
    φ = pair σ t (φ X) := by
  apply infinity_ext (b := b) (h.trans (infinity_over σ (φ X) t b).symm)
  exact (pair_y _ _ _).symm

theorem moving_value (b : Bool) :
    Spec.map (CommRingCat.ofHom (atBase σ t)) ≫ movingSection ℂ b =
      node (pair σ (if b then 1 else t) (if b then t else 1)) := by
  have he : (atBase σ t).comp (movingPlaneMap ℂ b).toRingHom =
      pair σ (if b then 1 else t) (if b then t else 1) := by
    apply pair_ext
    · intro c
      change atBase σ t ((movingPlaneMap ℂ b) (algebraMap ℂ P c)) = _
      rw [AlgHom.commutes, pair_coeff, atBase_const]
      exact atBase_const _ _ _
    · change atBase σ t ((movingPlaneMap ℂ b) (innerX ℂ)) = _
      rw [movingPlaneMap_x, pair_x]
      cases b <;> simp
    change atBase σ t ((movingPlaneMap ℂ b) (outerY ℂ)) = _
    rw [movingPlaneMap_y, pair_y]
    cases b <;> simp
  rw [movingSection, ← Category.assoc, ← Spec.map_comp, ← he]
  rfl

theorem infinity_value (b : Bool) :
    Spec.map (CommRingCat.ofHom (atBase σ t)) ≫ infinitySection ℂ b =
      infinity b (pair σ t 0) := by
  let f := (atBase σ t).comp (Polynomial.aeval (R := Polynomial ℂ) 0).toRingHom
  have h : Spec.map (CommRingCat.ofHom (atBase σ t)) ≫ infinitySection ℂ b =
      infinity b f := by
    rw [infinitySection, ← Category.assoc, ← Spec.map_comp]
    rfl
  have hf : infinity b f ≫ Q = Spec.map (CommRingCat.ofHom (atBase σ t)) := by
    rw [← h, Category.assoc, infinitySection_base, Category.comp_id]
  have hx : f X = 0 := by
    change atBase σ t (Polynomial.aeval (R := Polynomial ℂ) 0 X) = 0
    rw [Polynomial.aeval_X, map_zero]
  have he := read_infinity σ t b f hf
  rw [hx] at he
  rw [h, he]

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
