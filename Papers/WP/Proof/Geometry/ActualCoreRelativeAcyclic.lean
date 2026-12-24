import Papers.WP.Proof.Topology.RationalRelativeSingularLES
import Papers.WP.Proof.Geometry.ActualCoreRationalHomology

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set CategoryTheory CategoryTheory.Limits

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel WP.Topology.RelativeSingular

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual depth-δ core, embedded by the original subtype inclusion into Γ\ℍ. -/
abbrev actualCoreTopPair (δ : ℝ) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (OrbitSurface Γ)) (deepParabolicTruncation Γ δ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
@[simp] theorem actualCoreTopPair_map (δ : ℝ) :
    (actualCoreTopPair Γ δ).map.hom = actualCoreInclusionAtDepth Γ δ := rfl

variable (hf : OrbitSurface.area Γ univ ≠ ⊤) (δ : ℝ) (hδ : 0 < δ) (hquarter : δ < 1 / 4)

/-- The pair's inclusion map is literally the inverse in the accepted actual homology iso. -/
theorem actualCoreTopPair_inclusionMap (n : ℕ) :
    inclusionMap (actualCoreTopPair Γ δ) n =
      (actualCoreRationalHomologyIso Γ hf δ hδ hquarter n).inv := rfl

include hf hδ hquarter in
theorem isIso_actualCoreTopPair_inclusionMap (n : ℕ) :
    IsIso (inclusionMap (actualCoreTopPair Γ δ) n) := by
  rw [actualCoreTopPair_inclusionMap Γ hf δ hδ hquarter n]
  exact (actualCoreRationalHomologyIso Γ hf δ hδ hquarter n).isIso_inv

include hf hδ hquarter in
theorem actualCore_relative_π_eq_zero (n : ℕ) : π (actualCoreTopPair Γ δ) n = 0 := by
  let : IsIso (inclusionMap (actualCoreTopPair Γ δ) n) :=
    isIso_actualCoreTopPair_inclusionMap Γ hf δ hδ hquarter n
  exact zero_of_epi_comp _ (inclusionMap_comp_π (actualCoreTopPair Γ δ) n)

include hf hδ hquarter in
theorem actualCore_relative_δ_eq_zero (m : ℕ) :
    WP.Topology.RelativeSingular.δ (actualCoreTopPair Γ δ) m = 0 := by
  let : IsIso (inclusionMap (actualCoreTopPair Γ δ) m) :=
    isIso_actualCoreTopPair_inclusionMap Γ hf δ hδ hquarter m
  exact zero_of_comp_mono _ (δ_comp_inclusionMap (actualCoreTopPair Γ δ) m)

include hf hδ hquarter in
/-- The degree-zero endpoint uses the actual epimorphic quotient map, separately from successors. -/
theorem isZero_actualCore_relative_H0 : IsZero (group (actualCoreTopPair Γ δ) 0) :=
  IsZero.of_epi_eq_zero (π (actualCoreTopPair Γ δ) 0)
    (actualCore_relative_π_eq_zero Γ hf δ hδ hquarter 0)

include hf hδ hquarter in
/-- Exactness, with both actual maps zero, proves every positive relative group is zero. -/
theorem isZero_actualCore_relative_Hsucc (m : ℕ) :
    IsZero (group (actualCoreTopPair Γ δ) (m + 1)) :=
  (exact_at_relative (actualCoreTopPair Γ δ) m).isZero_of_both_zeros
    (actualCore_relative_π_eq_zero Γ hf δ hδ hquarter (m + 1))
    (actualCore_relative_δ_eq_zero Γ hf δ hδ hquarter m)

include hf hδ hquarter in
/-- All relative singular homology of the ORIGINAL pair (Γ\ℍ, actualCoreδ) vanishes. -/
theorem isZero_actualCore_relative_homology (n : ℕ) :
    IsZero (group (actualCoreTopPair Γ δ) n) := by
  cases n with
  | zero => exact isZero_actualCore_relative_H0 Γ hf δ hδ hquarter
  | succ m => exact isZero_actualCore_relative_Hsucc Γ hf δ hδ hquarter m

include hf in
theorem isZero_actualEighthCore_relative_homology (n : ℕ) :
    IsZero (group (actualCoreTopPair Γ (1 / 8)) n) :=
  isZero_actualCore_relative_homology Γ hf (1 / 8) (by norm_num) (by norm_num) n

end WP.Geometry.HyperbolicCusps
