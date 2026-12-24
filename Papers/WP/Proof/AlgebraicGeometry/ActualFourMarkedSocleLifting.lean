import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedLocalLabelChange
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! The remaining lifting problem for the original conic. -/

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

local notation "X" => (Polynomial.X : Polynomial ℂ)
variable {A K : Type} [CommRing A] [Field K]

/-- Single lifting problem over an arbitrary local scheme. The marked comparison
is only required on the quotient. The smooth parameters have already been
eliminated and no label choices remain. -/
def BoundaryTest : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] (a : R), a ≠ 0 → a * a = 0 →
    (∀ m ∈ IsLocalRing.maximalIdeal R, m * a = 0) →
    ∀ (p : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℂ))
      (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 4)
      (z : Spec (CommRingCat.of (R ⧸ Ideal.span {a})) ⟶ Patch ℂ),
      let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))
      let F₀ := cartesianStableFamily F i
      i ≫ p = z ≫ base → ¬ IsUnit (coeff z X) →
      MarkedFamilyIso F₀.prestable.projection (familyProjection ℂ z)
        F₀.prestable.marks (familyMark ℂ z) →
      ∃ w : Spec (CommRingCat.of R) ⟶ Patch ℂ, p = w ≫ base ∧
        Nonempty (MarkedFamilyIso F.prestable.projection (familyProjection ℂ w)
          F.prestable.marks (familyMark ℂ w))

theorem lift_small (h : BoundaryTest) [IsLocalRing A]
    (a : A) (ha : a ≠ 0) (ha' : a * a = 0)
    (hm : ∀ m ∈ IsLocalRing.maximalIdeal A, m * a = 0)
    (p : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of A)) 0 4)
    (π : Equiv.Perm (Fin 4))
    (z : Spec (CommRingCat.of (A ⧸ Ideal.span {a})) ⟶ Patch ℂ)
    (hg : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a}))) ≫ p = z ≫ base)
    (e : cartesianStableFamily F (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {a})))) ⟶ cartesianStableFamily (affineChart π) z) :
    ∃ w : Spec (CommRingCat.of A) ⟶ Patch ℂ, p = w ≫ base ∧
      Nonempty (F ⟶ cartesianStableFamily (affineChart π) w) := by
  by_cases hu : IsUnit (coeff z X)
  · have hI : Ideal.span {a} ^ 2 = ⊥ := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, pow_two, ha']
    obtain ⟨u, hg', he⟩ := irreducible_lift p F
      (irreducible_of_unit π _ hI F z hu e) π
    exact ⟨u ≫ toMarkedBase ℂ, hg', he⟩
  obtain ⟨w, hw, ⟨b⟩⟩ := h a ha ha' hm p (permute F π.symm) z hg hu
    (to_conic F π _ z e)
  exact ⟨w, hw, ⟨from_conic F π w b⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart
