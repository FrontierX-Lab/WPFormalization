import Papers.WP.Proof.Spectral.V5LowEnergyCarrier
import Papers.WP.Proof.Spectral.V5HeckeStatements

/-! Actual finite cusp charts and actual L2 constant-term kernels.
Only ordinary geometric chart properties are fields. No atlas inhabitant,
classical identification, spectral split theorem, or statistical result is asserted. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Cusps
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
open WP.Geometry.HyperbolicModel
open PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

def minusIdentity : SL(2, ℝ) :=
  ⟨!![-1, 0; 0, -1], by norm_num [Matrix.det_fin_two]⟩

def upperPoint (x : ℝ) (y : {y : ℝ // 0 < y}) : ℍ :=
  ⟨(x : ℂ) + (y.val : ℂ) * Complex.I, by simpa using y.property⟩

def horocyclePoint (c : SL(2, ℝ)) (x : ℝ) (y : {y : ℝ // 0 < y}) :
    ActualPDE.Surface Γ := OrbitSurface.projection Γ (c • upperPoint x y)

abbrev Cylinder (Y : ℝ) := {p : ℝ × ℝ // p.1 ∈ Ico (0 : ℝ) 1 ∧ Y < p.2}

def tailMap (c : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y) (p : Cylinder Y) :
    ActualPDE.Surface Γ :=
  horocyclePoint Γ c p.val.1 ⟨p.val.2, lt_trans hY p.property.2⟩

/-- Complete actual cusp-end atlas. Primitive stabilizers are stated in SL,
allowing either sign of the period-one unipotent. Hence no spin choice is lost. -/
structure CuspAtlas where
  count : ℕ
  scaling : Fin count → SL(2, ℝ)
  generator : Fin count → Γ
  positiveSign : Fin count → Bool
  conjugacy : ∀ j, (generator j : SL(2, ℝ)) = scaling j *
    (if positiveSign j then parabolicA 1 else minusIdentity * parabolicA 1) * (scaling j)⁻¹
  stabilizer : ∀ j (γ : Γ),
    (((scaling j)⁻¹ * (γ : SL(2, ℝ)) * scaling j : SL(2, ℝ)) 1 0 = 0) ↔
      ∃ m : ℤ, γ = (generator j) ^ m
  periodOne : ∀ j x y,
    horocyclePoint Γ (scaling j) (x + 1) y = horocyclePoint Γ (scaling j) x y
  height : Fin count → ℝ
  height_pos : ∀ j, 0 < height j
  injective : ∀ j, Function.Injective (tailMap Γ (scaling j) (height j) (height_pos j))
  disjoint : ∀ i j, i ≠ j → Disjoint
    (range (tailMap Γ (scaling i) (height i) (height_pos i)))
    (range (tailMap Γ (scaling j) (height j) (height_pos j)))
  core : Set (ActualPDE.Surface Γ)
  compact_core : IsCompact core
  exterior : univ \ core = ⋃ j,
    range (tailMap Γ (scaling j) (height j) (height_pos j))

variable {Γ} (C : CuspAtlas Γ)

/-- All positive heights, including below the injected cusp-end tail. -/
def pullback (f : ActualPDE.Surface Γ → ℂ) (j : Fin C.count) (x y : ℝ) : ℂ :=
  if hy : 0 < y then f (horocyclePoint Γ (C.scaling j) x ⟨y, hy⟩) else 0

def horocycleMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
def heightMeasure : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

/-- Product measurability and genuine slice integrability are explicit. A junk
Bochner integral of a nonintegrable slice cannot produce a zero Fourier mode. -/
def HasRegularPullback (f : ActualPDE.Surface Γ → ℂ) : Prop :=
  ∀ j, AEStronglyMeasurable (fun p : ℝ × ℝ => pullback C f j p.1 p.2)
      (horocycleMeasure.prod heightMeasure) ∧
    ∀ᵐ y ∂heightMeasure, Integrable (fun x => pullback C f j x y) horocycleMeasure

def HasZeroConstantTerms (f : ActualPDE.Surface Γ → ℂ) : Prop :=
  HasRegularPullback C f ∧ ∀ j,
    ∀ᵐ y ∂heightMeasure, (∫ x, pullback C f j x y ∂horocycleMeasure) = 0

/-- Classes with real L2 representatives satisfying the normal Fubini conditions.
No arbitrary chosen representative of an Lp equivalence class is tested. -/
def cuspClasses : Set (ActualPDE.L2Space Γ) :=
  {v | ∃ f : ActualPDE.Surface Γ → ℂ, ∃ hf : MemLp f 2 (ActualPDE.surfaceArea Γ),
    hf.toLp f = v ∧ HasZeroConstantTerms C f}

def cuspidalSubspace : Submodule ℂ (ActualPDE.L2Space Γ) :=
  (Submodule.span ℂ (cuspClasses C)).topologicalClosure

/-- Independent normal pullback/Fubini obligation on these actual charts. -/
def FubiniRepresentativeTarget : Prop :=
  (∀ f, MemLp f 2 (ActualPDE.surfaceArea Γ) → HasRegularPullback C f) ∧
  (∀ f g (hf : MemLp f 2 (ActualPDE.surfaceArea Γ))
    (hg : MemLp g 2 (ActualPDE.surfaceArea Γ)), hf.toLp f = hg.toLp g → ∀ j,
      (fun p : ℝ × ℝ => pullback C f j p.1 p.2) =ᵐ[horocycleMeasure.prod heightMeasure]
        (fun p : ℝ × ℝ => pullback C g j p.1 p.2))

/-- Closure introduces no extra vectors only after this classical theorem. -/
def CuspClosureIdentificationTarget : Prop :=
  (cuspidalSubspace C : Set (ActualPDE.L2Space Γ)) = cuspClasses C

variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

def cuspidalEigenspace (lam : ℝ) : Submodule ℂ (ActualPDE.L2Space Γ) :=
  eigenspace (ActualOperator.laplacian Γ hG) lam ⊓ cuspidalSubspace C

/-- At low energies residual multiplicity is the eigenspace orthogonal to the
whole cuspidal subspace, not a Boolean residual label on an eigenvalue. -/
def residualEigenspace (lam : ℝ) : Submodule ℂ (ActualPDE.L2Space Γ) :=
  if 0 ≤ lam ∧ lam < 1 / 4 then
    eigenspace (ActualOperator.laplacian Γ hG) lam ⊓ (cuspidalSubspace C)ᗮ else ⊥

def cuspidalLowMeasure : Measure ActualOperator.LowEnergy :=
  Measure.sum fun lam => if 0 < lam.val then
    extendedDimension (cuspidalEigenspace C hG lam.val) • Measure.dirac lam else 0

def residualLowMeasure : Measure ActualOperator.LowEnergy :=
  Measure.sum fun lam => if 0 < lam.val then
    extendedDimension (residualEigenspace C hG lam.val) • Measure.dirac lam else 0

/-- Ordinary reducing-space/low-spectrum identification, with full dimensions.
Identification with residues of Eisenstein series requires further scattering
objects and is not silently asserted here. No inhabitant is provided. -/
def SpectralSplitIdentificationTarget : Prop :=
  FubiniRepresentativeTarget C ∧ CuspClosureIdentificationTarget C ∧
  (∀ lam ∈ Ico (0 : ℝ) (1 / 4),
    eigenspace (ActualOperator.laplacian Γ hG) lam =
      cuspidalEigenspace C hG lam ⊔ residualEigenspace C hG lam) ∧
  ActualOperator.lowEnergyMeasure Γ hG = residualLowMeasure C hG + cuspidalLowMeasure C hG

/-- An atlas is not an arbitrary spectral split: classical independence of
geometric cusp normalizations is its own uninhabited target. -/
def AtlasIndependenceTarget (D : CuspAtlas Γ) : Prop :=
  cuspidalSubspace C = cuspidalSubspace D

end WP.V5.Task2.CriticalMoving.Cusps
