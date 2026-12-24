import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeNodeChartMaps
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleAffineCechMaps
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRankOneSheaf

/-! The genuine ambient relative node adjunction descends along its actual
faithfully flat affine étale chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

open AlgebraicGeometry CategoryTheory TensorProduct Algebra.TensorProduct
open scoped TensorProduct AlgebraicGeometry

namespace WP.AlgebraicGeometry.UniversalSmoothing

section Refinement

variable {R A C D B T V : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing D]
  [CommRing B] [CommRing T] [CommRing V] [Algebra R A] [Algebra A B] [Algebra A T] [Algebra A V]
  [Algebra R B] [Algebra R T] [Algebra R V] [IsScalarTower R A B] [IsScalarTower R A T]
  [IsScalarTower R A V] [Algebra.Etale A B] [Algebra.Etale A T] [Algebra.Etale A V]

private def chartOn (c : ActualAffineRelativeNodeChartMaps R C B) (f : B →ₐ[A] T) :
    ActualAffineRelativeNodeChartMaps R C T :=
  c.refine (f.restrictScalars R) (actualEtaleAlgHom_of_etale f)

private theorem chartOn_comp (c : ActualAffineRelativeNodeChartMaps R C B)
    (f : B →ₐ[A] T) (g : T →ₐ[A] V) :
    chartOn (chartOn c f) g = chartOn c (g.comp f) :=
  c.refine_comp (f.restrictScalars R) (g.restrictScalars R) _ _ _

private theorem chartOn_id (c : ActualAffineRelativeNodeChartMaps R C B) :
    chartOn c (AlgHom.id A B) = c :=
  c.refine_id _

private theorem frameValue_chartOn (l : ActualAffineRelativeNodeChartMaps R C B)
    (r : ActualAffineRelativeNodeChartMaps R D B) (f : B →ₐ[A] T) :
    f (l.frameUnit r : B) = ((chartOn l f).frameUnit (chartOn r f) : T) := by
  exact congrArg Units.val (l.frameUnit_refine r (f.restrictScalars R) (actualEtaleAlgHom_of_etale f))

end Refinement

variable {R A C B : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing B]
  [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

local notation "Pair" => B ⊗[A] B
local notation "Triple" => B ⊗[A] (B ⊗[A] B)

private abbrev p₁ : B →ₐ[A] Pair := Algebra.TensorProduct.includeLeft (R := A) (S := A)
private abbrev p₂ : B →ₐ[A] Pair := Algebra.TensorProduct.includeRight (R := A)
private abbrev m : Pair →ₐ[A] B := affineLineCechDiagonal (R := A) (B := B)
private abbrev p₁₂ : Pair →ₐ[A] Triple := affineLineCech₁₂ (R := A) (B := B)
private abbrev p₁₃ : Pair →ₐ[A] Triple := affineLineCech₁₃ (R := A) (B := B)
private abbrev p₂₃ : Pair →ₐ[A] Triple := affineLineCech₂₃ (R := A) (B := B)

private theorem diag_comp_p₁ : (m (A := A)).comp p₁ = AlgHom.id A B := by
  simp [affineLineCechDiagonal]

private theorem diag_comp_p₂ : (m (A := A)).comp p₂ = AlgHom.id A B := by
  simp [affineLineCechDiagonal]

private theorem p₁₃_comp_p₁ :
    (p₁₃ (A := A) (B := B)).comp p₁ = (p₁₂ (A := A) (B := B)).comp p₁ := by
  ext x
  simp [affineLineCech₁₃, affineLineCech₁₂]

private theorem p₁₃_comp_p₂ :
    (p₁₃ (A := A) (B := B)).comp p₂ = (p₂₃ (A := A) (B := B)).comp p₂ := by
  ext x
  simp [affineLineCech₁₃, affineLineCech₂₃]

private theorem p₂₃_comp_p₁ :
    (p₂₃ (A := A) (B := B)).comp p₁ = (p₁₂ (A := A) (B := B)).comp p₂ := by
  ext x
  simp [affineLineCech₁₂, affineLineCech₂₃]

variable [Algebra.Etale A B]

local instance : Algebra.Etale A Pair := actualEtaleAffineCechPair_etale A B
local instance : Algebra.Etale A Triple := actualEtaleAffineCechTriple_etale A B

variable (c : ActualAffineRelativeNodeChartMaps R C B)

/-- The actual tensor-pair transition induced by the two node chart projections. -/
def actualEtaleNodeAdjunctionCechUnit : Pairˣ :=
  (chartOn c p₁).frameUnit (chartOn c p₂)

/-- The genuine transition trivializes on the original affine diagonal. -/
theorem actualEtaleNodeAdjunctionCechUnit_diag :
    m (actualEtaleNodeAdjunctionCechUnit (A := A) c : Pair) = 1 := by
  have h := frameValue_chartOn (chartOn c (p₁ (A := A))) (chartOn c (p₂ (A := A))) m
  rw [chartOn_comp, chartOn_comp, diag_comp_p₁, diag_comp_p₂, chartOn_id,
    ActualAffineRelativeNodeChartMaps.frameUnit_diag] at h
  exact h

/-- The actual transition satisfies the Čech law on the original tensor triple. -/
theorem actualEtaleNodeAdjunctionCechUnit_cocycle :
    p₁₂ (actualEtaleNodeAdjunctionCechUnit (A := A) c : Pair) *
      p₂₃ (actualEtaleNodeAdjunctionCechUnit (A := A) c : Pair) =
      p₁₃ (actualEtaleNodeAdjunctionCechUnit (A := A) c : Pair) := by
  have h₁₂ := frameValue_chartOn (chartOn c (p₁ (A := A))) (chartOn c (p₂ (A := A))) p₁₂
  have h₂₃ := frameValue_chartOn (chartOn c (p₁ (A := A))) (chartOn c (p₂ (A := A))) p₂₃
  have h₁₃ := frameValue_chartOn (chartOn c (p₁ (A := A))) (chartOn c (p₂ (A := A))) p₁₃
  rw [chartOn_comp, chartOn_comp] at h₁₂ h₂₃ h₁₃
  rw [p₂₃_comp_p₁] at h₂₃
  rw [p₁₃_comp_p₁, p₁₃_comp_p₂] at h₁₃
  unfold actualEtaleNodeAdjunctionCechUnit
  rw [h₁₂, h₂₃, h₁₃]
  let left := chartOn c ((p₁₂ (A := A) (B := B)).comp p₁)
  let middle := chartOn c ((p₁₂ (A := A) (B := B)).comp p₂)
  let right := chartOn c ((p₂₃ (A := A) (B := B)).comp p₂)
  exact congrArg (fun u : Tripleˣ => (u : Triple)) (left.frameUnit_cocycle middle right).symm

variable [Module.FaithfullyFlat A B]

/-- The genuine relative node line on the original affine ground. -/
def actualEtaleNodeAdjunctionCechSheaf : (Spec (CommRingCat.of A)).Modules :=
  recoveredAffineCechLineSheaf (actualEtaleNodeAdjunctionCechUnit (A := A) c)
    (actualEtaleNodeAdjunctionCechUnit_diag c)
    (actualEtaleNodeAdjunctionCechUnit_cocycle c)

/-- The descended actual adjunction sheaf is locally free. -/
theorem actualEtaleNodeAdjunctionCechSheaf_locallyFree :
    (actualEtaleNodeAdjunctionCechSheaf (A := A) c).IsLocallyFree :=
  recoveredAffineCechLineSheaf_locallyFree _ _ _

/-- Pullback recovers the actual ordered node frame over its étale chart. -/
def actualEtaleNodeAdjunctionCechSheaf_pullback :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (actualEtaleNodeAdjunctionCechSheaf (A := A) c) ≅
        SheafOfModules.unit (Spec (CommRingCat.of B)).ringCatSheaf :=
  recoveredAffineCechLineSheaf_pullback _ _ _

end WP.AlgebraicGeometry.UniversalSmoothing
