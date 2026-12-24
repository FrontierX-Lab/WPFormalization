import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedCoordinates

/-! Framing the two global coefficient domains, without shrinking their complex loci. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))

open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

abbrev Frame := ∀ (b : Bool) (i : Fin 1),
  unit X₁ ≅ markedCotangent (cartesianStableFamily (normalized b).family (𝟙 X₁)) i

def fullPieces (f : Frame) : Pieces normalized 1 := fun i => {
  B := X₁
  affine := inferInstance
  j := 𝟙 X₁
  immersion := inferInstance
  coordinates := coordinates
  x := coordinates.read i.2.val
  mem := Set.mem_univ _
  center := (Category.comp_id _).trans (atPoint_read _ i.2.property)
  frames := f i.1 }

def label (b : Bool) : Index normalized :=
  ⟨b, atPoint 0, by
    change atPoint 0 ≫ actualOnePointNormalizedChartGround = 𝟙 _
    rw [← affineIso_over, ← Category.assoc, atPoint_affineIso, param_scalar]⟩

theorem fullPieces_domain (f : Frame) (i : Index normalized) :
    ((fullPieces f) i).coordinates.domain = Set.univ := rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
