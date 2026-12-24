import Papers.WP.Proof.AlgebraicGeometry.ActualStableFourMarkedMonomorphicCover
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! The actual smooth parameter scheme is the thrice-punctured projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.ThreePatchBase WP.AlgebraicGeometry.MarkedCurves
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.SmoothBaseP1

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis
local notation "R₀" => BaseRing ℂ
local notation "ρ₀" => parameterMap ℂ
local notation "U₀" => Spec (CommRingCat.of R₀)
local notation "g₀" => RelativeP1.basePoint ℂ R₀ ρ₀
local notation "a₀" => Spec.map (CommRingCat.ofHom ρ₀)

variable {T : Scheme.{0}}

local notation "line" => linePolynomialChart ℂ false
local notation "plane" => Spec (CommRingCat.of (Polynomial ℂ))
local notation "X" => (Polynomial.X : Polynomial ℂ)

private theorem hits_constant {K : Type} [Field K] (ρ : Polynomial ℂ →+* K)
    (c : ℂ) (h : ρ X = ρ (Polynomial.C c)) (z : Spec (CommRingCat.of K)) :
    (Spec.map (CommRingCat.ofHom ρ) ≫ line) z ∈ Set.range (affinePoint ℂ c) := by
  let σ := ρ.comp Polynomial.C
  have he : Spec.map (CommRingCat.ofHom σ) ≫ affinePoint ℂ c =
      Spec.map (CommRingCat.ofHom ρ) ≫ line := by
    rw [affinePoint, ← Category.assoc, ← Spec.map_comp]
    apply congrArg (fun a => Spec.map a ≫ line)
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro x
      change σ (Polynomial.aeval c (Polynomial.C x)) = ρ (Polynomial.C x)
      rw [Polynomial.aeval_C]
      rfl
    change σ (Polynomial.aeval c X) = ρ X
    rw [Polynomial.aeval_X]
    exact h.symm
  exact ⟨Spec.map (CommRingCat.ofHom σ) z, congrArg (fun f => f z) he⟩

private theorem nonconstant {K : Type} [Field K] (ρ : Polynomial ℂ →+* K)
    (z : Spec (CommRingCat.of K))
    (ha : ∀ i, (Spec.map (CommRingCat.ofHom ρ) ≫ line) z ∉ Set.range (specialPoint ℂ i)) :
    (Spec.map (CommRingCat.ofHom ρ) ≫ line) z ∈ Set.range (commonToLine ℂ) := by
  have h : ρ X ≠ 0 := by
    intro he
    exact ha 0 (hits_constant ρ 0 (by rw [he, map_zero, map_zero]) z)
  have h' : ρ X ≠ 1 := by
    intro he
    exact ha 1 (hits_constant ρ 1 (by rw [he, map_one, map_one]) z)
  have hu : IsUnit (ρ (X * (X - 1))) := by
    rw [map_mul, map_sub, map_one, isUnit_iff_ne_zero]
    exact mul_ne_zero h (sub_ne_zero.mpr h')
  let ψ : R₀ →+* K := IsLocalization.Away.lift (X * (X - 1)) hu
  have he : Spec.map (CommRingCat.ofHom ψ) ≫ a₀ = Spec.map (CommRingCat.ofHom ρ) := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun x => IsLocalization.Away.lift_eq (S := R₀) _ hu x)
  refine ⟨Spec.map (CommRingCat.ofHom ψ) z, ?_⟩
  rw [← Scheme.Hom.comp_apply, commonToLine, ← Category.assoc, he]

theorem common_complement (x : projectiveLine ℂ)
    (ha : ∀ i, x ∉ Set.range (specialPoint ℂ i)) : x ∈ Set.range (commonToLine ℂ) := by
  have h : x ∈ Scheme.Hom.opensRange line := by
    rw [primary_range]
    by_contra hn
    apply ha 2
    change x ∈ Set.range (infinityPoint ℂ)
    rw [ProjectiveLineRigidity.infinity_range]
    exact hn
  obtain ⟨r, rfl⟩ := Scheme.Hom.mem_opensRange.mp h
  let z : Spec (CommRingCat.of ((plane).residueField r)) :=
    IsLocalRing.closedPoint ((plane).residueField r)
  let ρ := (Spec.preimage ((plane).fromSpecResidueField r)).hom
  have he : (Spec.map (CommRingCat.ofHom ρ) ≫ line) z = (line) r := by
    rw [Scheme.Hom.comp_apply, show Spec.map (CommRingCat.ofHom ρ) =
      (plane).fromSpecResidueField r from Spec.map_preimage _]
    exact congrArg (fun y => (line) y) ((plane).fromSpecResidueField_apply r z)
  rw [← he] at ha ⊢
  exact nonconstant ρ z ha

/-- Factor any family of fourth points disjoint from all three fixed sections. -/
theorem common_factor (z : T ⟶ projectiveLine ℂ)
    (h : ∀ (x : T) i, z x ∉ Set.range (specialPoint ℂ i)) :
    ∃ u : T ⟶ U₀, u ≫ commonToLine ℂ = z := by
  have hs : Set.range z ⊆ Set.range (commonToLine ℂ) := by
    rintro _ ⟨x, rfl⟩
    exact common_complement _ (h x)
  exact ⟨IsOpenImmersion.lift (commonToLine ℂ) z hs, IsOpenImmersion.lift_fac _ _ _⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart
