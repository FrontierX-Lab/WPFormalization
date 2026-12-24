import Papers.WP.Proof.Geometry.ActualNodalExtRosenlicht
import Mathlib.Algebra.Category.ModuleCat.Kernels

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry WP.Geometry.ConicNativeExt WP.Geometry.NodeBalancedDifferentials
namespace WP.Geometry.NodeResidueExact
variable (K : Type) [Field K]

/-- All pairs of genuine branch differentials with at most a simple pole; no balance imposed. -/
def polePairSubmodule : Submodule (NodeRing K) (BranchPair K) where
  carrier := {ω | SimplePole K ω.1 ∧ SimplePole K ω.2}
  zero_mem' := ⟨⟨0, (polynomialLog_zero K).symm⟩, ⟨0, (polynomialLog_zero K).symm⟩⟩
  add_mem' := by
    rintro ω η ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    refine ⟨⟨p + r, ?_⟩, ⟨q + s, ?_⟩⟩
    · change ω.1 + η.1 = _
      rw [hp, hr, polynomialLog_add]
    · change ω.2 + η.2 = _
      rw [hq, hs, polynomialLog_add]
  smul_mem' := by
    rintro a ω ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    refine ⟨⟨NodeAlgebra.leftBranch K a * p, ?_⟩,
      ⟨NodeAlgebra.rightBranch K a * q, ?_⟩⟩
    · rw [branch_smul_fst, hp, polynomialLog_mul]
    · rw [branch_smul_snd, hq, polynomialLog_mul]

abbrev PolePairs := polePairSubmodule K

/-- The actual residual field, with the node algebra acting by the original common origin. -/
def originModule : ModuleCat (NodeRing K) :=
  letI : Module (NodeRing K) K := Module.compHom K (NodeAlgebra.nodeResidue K).toRingHom
  ModuleCat.of (NodeRing K) K

/-- Sum of the two TRUE differential residues, linear for the actual common-origin action. -/
def sumResidue : PolePairs K →ₗ[NodeRing K] originModule K where
  toFun ω := residueSum K ω.val
  map_add' ω η := by
    change laurentResidue K (ω.val.1 + η.val.1) +
      laurentResidue K (ω.val.2 + η.val.2) =
      (laurentResidue K ω.val.1 + laurentResidue K ω.val.2) +
        (laurentResidue K η.val.1 + laurentResidue K η.val.2)
    rw [map_add, map_add]
    abel
  map_smul' a ω := by
    change laurentResidue K ((a • ω.val).1) + laurentResidue K ((a • ω.val).2) =
      NodeAlgebra.nodeResidue K a *
        (laurentResidue K ω.val.1 + laurentResidue K ω.val.2)
    rcases ω.property with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    rw [branch_smul_fst, branch_smul_snd, hp, hq,
      ← polynomialLog_mul, ← polynomialLog_mul, residue_polynomialLog,
      residue_polynomialLog, residue_polynomialLog, residue_polynomialLog,
      Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, ← branch_origins_eq K a]
    exact (mul_add _ _ _).symm

theorem sumResidue_apply (ω : PolePairs K) :
    sumResidue K ω = laurentResidue K ω.val.1 + laurentResidue K ω.val.2 := rfl

/-- A prescribed residue comes from the actual differential (r dT/T,0). -/
theorem sumResidue_surjective : Function.Surjective (sumResidue K) := by
  intro r
  change K at r
  refine ⟨⟨(polynomialLog K (C r), 0),
    ⟨⟨C r, rfl⟩, ⟨0, (polynomialLog_zero K).symm⟩⟩⟩, ?_⟩
  change laurentResidue K (polynomialLog K (C r)) + laurentResidue K 0 = r
  simp only [residue_polynomialLog, map_zero, coeff_C_zero, add_zero]

theorem balanced_le_poles : balancedSubmodule K ≤ polePairSubmodule K :=
  fun _ h => ⟨h.1, h.2.1⟩

/-- Forgetting balance retains the actual differential pair and its original node action. -/
def balancedInclusion : BalancedForms K →ₗ[NodeRing K] PolePairs K :=
  Submodule.inclusion (balanced_le_poles K)

theorem balancedInclusion_apply (ω : BalancedForms K) : (balancedInclusion K ω).val = ω.val :=
  rfl

theorem balancedInclusion_injective : Function.Injective (balancedInclusion K) :=
  Submodule.inclusion_injective (balanced_le_poles K)

/-- The kernel condition is the independent original Balanced condition, not an assumed field. -/
theorem balancedInclusion_range_eq_ker :
    LinearMap.range (balancedInclusion K) = LinearMap.ker (sumResidue K) := by
  ext ω
  constructor
  · rintro ⟨η, rfl⟩
    exact residue_balance K η
  · intro h
    refine ⟨⟨ω.val, ⟨ω.property.1, ω.property.2, h⟩⟩, ?_⟩
    rfl

theorem residue_exact : Function.Exact (balancedInclusion K) (sumResidue K) :=
  LinearMap.exact_iff.mpr (balancedInclusion_range_eq_ker K).symm

theorem residue_comp_zero : (sumResidue K).comp (balancedInclusion K) = 0 := by
  ext ω
  exact residue_balance K ω

/-- The actual short complex with all-pole-pair middle term and residual-field quotient. -/
def residueComplex : ShortComplex (ModuleCat (NodeRing K)) :=
  ShortComplex.moduleCatMk (balancedInclusion K) (sumResidue K) (residue_comp_zero K)

/-- Genuine short exactness, including the surjective right arrow. -/
theorem residue_shortExact : (residueComplex K).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (residue_exact K)
  · exact (ModuleCat.mono_iff_injective _).mpr (balancedInclusion_injective K)
  · exact (ModuleCat.epi_iff_surjective _).mpr (sumResidue_surjective K)

/-- The actual balanced inclusion is also the universal categorical kernel. -/
def residueKernelIsLimit : IsLimit (KernelFork.ofι
    (ModuleCat.ofHom (balancedInclusion K)) (ModuleCat.hom_ext (residue_comp_zero K))) :=
  ModuleCat.isLimitKernelFork _ _ (residue_exact K) (balancedInclusion_injective K)

variable (S : Submonoid (NodeRing K))

def localizedInclusion : LocalizedModule S (BalancedForms K) →ₗ[NodeRing K]
    LocalizedModule S (PolePairs K) :=
  IsLocalizedModule.map S (LocalizedModule.mkLinearMap S (BalancedForms K))
    (LocalizedModule.mkLinearMap S (PolePairs K)) (balancedInclusion K)

def localizedResidue : LocalizedModule S (PolePairs K) →ₗ[NodeRing K]
    LocalizedModule S (originModule K) :=
  IsLocalizedModule.map S (LocalizedModule.mkLinearMap S (PolePairs K))
    (LocalizedModule.mkLinearMap S (originModule K)) (sumResidue K)

theorem localized_exact : Function.Exact (localizedInclusion K S) (localizedResidue K S) :=
  LocalizedModule.map_exact S (balancedInclusion K) (sumResidue K) (residue_exact K)

theorem localized_inclusion_injective : Function.Injective (localizedInclusion K S) :=
  IsLocalizedModule.map_injective S (LocalizedModule.mkLinearMap S (BalancedForms K))
    (LocalizedModule.mkLinearMap S (PolePairs K)) _ (balancedInclusion_injective K)

theorem localized_residue_surjective : Function.Surjective (localizedResidue K S) :=
  IsLocalizedModule.map_surjective S (LocalizedModule.mkLinearMap S (PolePairs K))
    (LocalizedModule.mkLinearMap S (originModule K)) _ (sumResidue_surjective K)

/-- The localized residue is induced by the original TRUE differential residue on fractions. -/
theorem localizedResidue_mk (ω : PolePairs K) (s : S) :
    localizedResidue K S (LocalizedModule.mk ω s) =
      LocalizedModule.mk (sumResidue K ω) s :=
  IsLocalizedModule.map_LocalizedModules S (sumResidue K) ω s

end WP.Geometry.NodeResidueExact
