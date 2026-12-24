import Papers.WP.Proof.AlgebraicGeometry.ActualValuedExceptionalBranch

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
open NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
open ProjectiveComponentSpecialPoints NodeIntersection ComponentStability
open WP.AlgebraicGeometry.NodalH1
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

open scoped WP.Geometry.GeneralFieldFibre
namespace Exceptional

variable {K : Type} [Field K] (σ : ℂ[X] →+* K) (hσ : σ X = 0)

local notation "o" => IsLocalRing.closedPoint K
local notation "F" => BaseChange.Fibre ℂ K σ
local notation "L" => RelativeP1.Line ℂ K σ
local notation "H" => RelativeP1.polynomialChart ℂ K σ
local notation "W₀" => BaseChange.polynomialChart ℂ K σ
local notation "m" => ConicContraction.morphism ℂ K σ false
local notation "e" => GeneralFibreGlobal.zeroFibreIso ℂ K σ hσ
local notation "J" => componentMorphism K

abbrev centre := (value (0 : K) ≫ H false) o
abbrev exceptional : Set (F) := (m) ⁻¹' {centre σ}
abbrev tail (r : K) := (value r ≫ W₀ true) o


theorem away (x : L) : x ≠ centre σ ↔ x ∈ Set.range (H true) := by
  have h : (Set.range (H true))ᶜ = {centre σ} := by
    have h' : Set.range (value (0 : K) ≫ H false) = (Set.range (H true))ᶜ :=
      RelativeP1.zero_chartMark_range ℂ K σ false
    rw [← h']
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      rw [Subsingleton.elim z (o)]
      rfl
    rintro rfl
    exact ⟨o,rfl⟩
  change x ∉ ({centre σ} : Set (L)) ↔ x ∈ Set.range (H true)
  rw [← h, Set.mem_compl_iff, not_not]

theorem preimage (x : F) : (m) x ≠ centre σ ↔ x ∈ Set.range (W₀ false) := by
  rw [away]
  exact (ConicContraction.range_iff (ConicContraction.square ℂ K σ false).flip x).symm

theorem branch (b : Bool) : (Set.range (W₀ b))ᶜ = (e).hom ⁻¹' Set.range (J (!b)) := by
  rw [← branch_complement, Set.preimage_compl]
  congr 1
  have he : Set.range (W₀ b) = Set.range (GeneralFieldFibre.polynomialChart ℂ K σ b) := by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange,
      BaseChange.polynomialChart_range, GeneralFieldFibre.polynomialChart_range]
    rfl
  rw [he, ← zero_infinity_comparison ℂ K σ hσ b]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨z,?_⟩
    change infinityChart K b z = (e).hom ((e).inv (infinityChart K b z))
    exact congrArg (fun f => f (infinityChart K b z)) (e).inv_hom_id.symm
  rintro ⟨z,hz⟩
  refine ⟨z,?_⟩
  change (e).inv (infinityChart K b z) = x
  rw [show infinityChart K b z = (e).hom x from hz]
  exact congrArg (fun f => f x) (e).hom_inv_id

theorem exceptional_eq : exceptional σ = (e).hom ⁻¹' Set.range (J true) := by
  have h : (Set.range (W₀ false))ᶜ = (e).hom ⁻¹' Set.range (J true) := branch σ hσ false
  rw [← h]
  ext x
  change (m) x = centre σ ↔ x ∉ Set.range (W₀ false)
  rw [← preimage, not_not]

end Exceptional

end WP.AlgebraicGeometry.MarkedCurves.SepTree
