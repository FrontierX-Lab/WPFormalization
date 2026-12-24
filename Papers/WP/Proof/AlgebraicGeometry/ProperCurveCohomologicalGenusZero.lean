import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyZero

/-! The proper-curve genus convention of Stacks Definition 53.8.1 (tag 0BY6):
proper, dimension ONE, structural H0 equal to the ground field; genus is dim H1.
No full Euler characteristic, higher vanishing or derived-family theorem is asserted. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace WP.AlgebraicGeometry.CurveGenus
open WP.Geometry ProjectiveH1
variable {K : Type u} [Field K] {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of K))

/-- The geometric domain is part of the STANDARD definition, not desired output
fields. All these properties are separately proved for each original endpoint below.
Finiteness is explicit so finrank cannot hide an infinite-dimensional cohomology group. -/
def properCurveGenus (_hp : IsProper q) (_hdim : topologicalKrullDim X = 1)
    (_h0 : Function.Bijective (GroundSections.constants q))
    (_hfinite : Module.Finite K (nativeStructureCohomology q 1)) : ℕ :=
  Module.finrank K (nativeStructureCohomology q 1)

/-- The two-degree numerical normalization, not a statement about a full Euler
characteristic or any unproved higher cohomology group. -/
theorem properCurveGenus_twoTermNormalization (hp : IsProper q)
    (hdim : topologicalKrullDim X = 1) (h0 : Function.Bijective (GroundSections.constants q))
    (hfinite : Module.Finite K (nativeStructureCohomology q 1)) :
    (properCurveGenus q hp hdim h0 hfinite : ℤ) =
      1 - (Module.finrank K (nativeStructureCohomology q 0) : ℤ) +
        (Module.finrank K (nativeStructureCohomology q 1) : ℤ) := by
  rw [degreeZero_finrank q h0]
  simp only [properCurveGenus, Nat.cast_one, sub_self, zero_add]

variable (K)

def conicGenus : ℕ := properCurveGenus (ProjectiveNode.structureMorphism K)
  (ProjectiveNode.structureMorphism_proper K) (conic_dimension K)
  (NodalConicSections.constants_bijective K) (NodalH1.conicH1_finite K)

theorem conic_genus_zero : conicGenus K = 0 := NodalH1.conicH1_finrank K

def lineGenus : ℕ := properCurveGenus (NonzeroProjectiveLine.lineStructureMorphism K)
  (ProjectiveLineRigidity.lineStructure_proper K) (line_dimension K)
  (ProjectiveLineSections.constants_bijective K) (ProjectiveH1.lineH1_finite K)

theorem line_genus_zero : lineGenus K = 0 := ProjectiveH1.lineH1_finrank K

variable (L : Type u) [Field L] (ρ : Polynomial K →+* L)

/-- The ORIGINAL literal fibre and its ORIGINAL L-ground morphism supply every
geometric/cohomological input. No scalar restriction or surjectivity of rho is required. -/
def fieldFibreGenus : ℕ := properCurveGenus (GeneralFieldFibre.structureMorphism K L ρ)
  (fieldFibre_proper K L ρ) (fieldFibre_dimension K L ρ)
  (FieldFibreSections.constants_bijective K L ρ) (NodalH1.all_fieldFibreH1_finite K L ρ)

theorem fieldFibre_genus_zero : fieldFibreGenus K L ρ = 0 :=
  NodalH1.all_fieldFibreH1_finrank K L ρ

end WP.AlgebraicGeometry.CurveGenus
