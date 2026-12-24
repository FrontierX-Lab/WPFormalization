import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedDualCoordinates
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! The smooth case of infinitesimal parameter rigidity for the affine conic chart. -/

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

open scoped DualNumber
open NodeAlgebra
variable {K : Type} [Field K]
local notation "D₀" => Spec (CommRingCat.of K[ε])
local notation "k₀" => Spec (CommRingCat.of K)
local notation "red" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (TrivSqZeroExt.fstHom K K K)))
local notation "pr" => Spec.algebraMap K K[ε]
local notation "emb" => ProjectiveMarkedSmoothing.baseEmbedding ℂ
local notation "X" => (Polynomial.X : Polynomial ℂ)


/-- The section at the closed point followed by projection gives the constant test. -/
def constant {T : Scheme.{0}} (u : D₀ ⟶ T) : D₀ ⟶ T := pr ≫ red ≫ u

theorem constant_reduced {T : Scheme.{0}} (u : D₀ ⟶ T) :
    red ≫ constant u = red ≫ u := by
  unfold constant
  rw [← Category.assoc, infinitesimal_section, Category.id_comp]

theorem coeff_constant (a : D₀ ⟶ Patch ℂ) :
    coeff (constant a) X = algebraMap K K[ε] (coeff a X).fst := by
  unfold constant Spec.algebraMap
  rw [coeff_comp, coeff_comp]
  rfl

theorem coeff_not_one (a : D₀ ⟶ Patch ℂ) :
    (coeff a X).fst ≠ 1 := by
  obtain ⟨ρ, h, he⟩ := exists_point (red ≫ a)
  have he' : coeff (red ≫ a) = ρ := by
    have hp := coeff_map (red ≫ a)
    rw [he] at hp ⊢
    rw [GeneralMarkedFibre.openPoint_embedding] at hp
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hp)
  rw [coeff_comp] at he'
  unfold GeneralFieldFibre.scalarValue at h
  rw [← he'] at h
  exact h

private theorem smooth_factor (a : D₀ ⟶ Patch ℂ) (h : (coeff a X).fst ≠ 0) :
    ∃ u : D₀ ⟶ U₀, u ≫ toMarkedBase ℂ = a := by
  have hu : IsUnit (coeff a (X * (X - 1))) := by
    rw [map_mul, map_sub, map_one, TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one]
    exact mul_ne_zero h (sub_ne_zero.mpr (coeff_not_one a))
  let ψ : R₀ →+* K[ε] := IsLocalization.Away.lift (X * (X - 1)) hu
  refine ⟨Spec.map (CommRingCat.ofHom ψ), (cancel_mono emb).mp ?_⟩
  rw [Category.assoc, toMarkedBase_original, ← coeff_map, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun x => IsLocalization.Away.lift_eq (S := R₀) _ hu x)

/-- A comparison with the constant test forces constancy when the closed point is smooth. -/
theorem smooth_constant (π : Equiv.Perm (Fin 4)) (a : D₀ ⟶ Patch ℂ)
    (h : (coeff a X).fst ≠ 0) (hg : a ≫ base = constant a ≫ base)
    (f : cartesianStableFamily (affineChart π) a ⟶
      cartesianStableFamily (affineChart π) (constant a)) : a = constant a := by
  obtain ⟨u, rfl⟩ := smooth_factor a h
  have he : constant (u ≫ toMarkedBase ℂ) = constant u ≫ toMarkedBase ℂ := by
    simp only [constant, Category.assoc]
  rw [he] at hg f ⊢
  exact congrArg (fun z => z ≫ toMarkedBase ℂ) (smooth_patch_unique π _ _ hg f)

end WP.AlgebraicGeometry.MarkedCurves.FourChart
