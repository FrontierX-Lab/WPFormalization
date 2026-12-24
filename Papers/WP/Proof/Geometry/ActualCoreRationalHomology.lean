import Math.Topology.RationalHomologyHomotopyEquiv
import Papers.WP.Proof.Geometry.ActualCoreAtDepth

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set CategoryTheory

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel WP.Topology.RationalHomology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤) (δ : ℝ) (hδ : 0 < δ) (hquarter : δ < 1 / 4)

/-- The actual deformation retraction induces an isomorphism in every degree. -/
def actualCoreRationalHomologyIso (n : ℕ) :
    group (OrbitSurface Γ) n ≅ group (deepParabolicTruncation Γ δ) n :=
  homotopyEquivIso (actualCoreHomotopyEquivAtDepth Γ hf δ hδ hquarter) n

@[simp] theorem actualCoreRationalHomologyIso_hom (n : ℕ) :
    (actualCoreRationalHomologyIso Γ hf δ hδ hquarter n).hom =
      map (actualCoreRetractionAtDepth Γ hf δ hδ hquarter) n := rfl

@[simp] theorem actualCoreRationalHomologyIso_inv (n : ℕ) :
    (actualCoreRationalHomologyIso Γ hf δ hδ hquarter n).inv =
      map (actualCoreInclusionAtDepth Γ δ) n := rfl

/-- The two literal induced maps are inverse, rather than merely isomorphic objects. -/
theorem actualCoreRationalHomology_retract_include (n : ℕ) :
    map (actualCoreRetractionAtDepth Γ hf δ hδ hquarter) n ≫
      map (actualCoreInclusionAtDepth Γ δ) n = 𝟙 (group (OrbitSurface Γ) n) :=
  (actualCoreRationalHomologyIso Γ hf δ hδ hquarter n).hom_inv_id

theorem actualCoreRationalHomology_include_retract (n : ℕ) :
    map (actualCoreInclusionAtDepth Γ δ) n ≫
      map (actualCoreRetractionAtDepth Γ hf δ hδ hquarter) n =
        𝟙 (group (deepParabolicTruncation Γ δ) n) :=
  (actualCoreRationalHomologyIso Γ hf δ hδ hquarter n).inv_hom_id

include hf hδ hquarter in
theorem finrank_actualCoreRationalHomology (n : ℕ) :
    Module.finrank ℚ (group (OrbitSurface Γ) n) =
      Module.finrank ℚ (group (deepParabolicTruncation Γ δ) n) :=
  (actualCoreRationalHomologyIso Γ hf δ hδ hquarter n).toLinearEquiv.finrank_eq

/-- Both cores are the original truncations of the same actual orbit surface. -/
def actualCoreDepthEighthRationalHomologyIso (n : ℕ) :
    group (deepParabolicTruncation Γ δ) n ≅
      group (deepParabolicTruncation Γ (1 / 8)) n :=
  homotopyEquivIso (actualCoreDepthEighthHomotopyEquiv Γ hf δ hδ hquarter) n

@[simp] theorem actualCoreDepthEighthRationalHomologyIso_hom (n : ℕ) :
    (actualCoreDepthEighthRationalHomologyIso Γ hf δ hδ hquarter n).hom =
      map ((actualCoreRetraction Γ hf).comp (actualCoreInclusionAtDepth Γ δ)) n := rfl

@[simp] theorem actualCoreDepthEighthRationalHomologyIso_inv (n : ℕ) :
    (actualCoreDepthEighthRationalHomologyIso Γ hf δ hδ hquarter n).inv =
      map ((actualCoreRetractionAtDepth Γ hf δ hδ hquarter).comp
        (actualCoreInclusion Γ)) n := rfl

include hf hδ hquarter in
theorem finrank_actualCoreDepthEighthRationalHomology (n : ℕ) :
    Module.finrank ℚ (group (deepParabolicTruncation Γ δ) n) =
      Module.finrank ℚ (group (deepParabolicTruncation Γ (1 / 8)) n) :=
  (actualCoreDepthEighthRationalHomologyIso Γ hf δ hδ hquarter n).toLinearEquiv.finrank_eq

end WP.Geometry.HyperbolicCusps
