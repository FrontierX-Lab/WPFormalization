import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroCommonReduction
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! Coordinates and infinitesimal tests for the actual four-marked affine conic chart. -/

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


theorem infinitesimal_section : red ≫ pr = 𝟙 _ := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun _ => rfl)

theorem infinitesimal_zero {x y : K[ε]} (hx : x.fst = 0) (hy : y.fst = 0) :
    x * y = 0 := by
  ext <;> simp [hx, hy]

private theorem prime_criterion (P : PrimeSpectrum K[ε]) (x : K[ε]) :
    x ∈ P.asIdeal ↔ x.fst = 0 := by
  constructor
  · intro h
    by_contra hx
    have hu := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hx)
    exact P.isPrime.ne_top (P.asIdeal.eq_top_of_isUnit_mem h hu)
  intro h
  have hf : x * x ∈ P.asIdeal := infinitesimal_zero h h ▸ P.asIdeal.zero_mem
  exact (P.isPrime.mem_or_mem hf).elim id id

theorem dual_surjective : Function.Surjective red := by
  intro x
  refine ⟨(pr) x, ?_⟩
  apply PrimeSpectrum.ext
  exact Ideal.ext (fun z => (prime_criterion _ z).trans (prime_criterion _ z).symm)

variable {A : Type} [CommRing A]

/-- Polynomial coordinate of a morphism to the actual affine patch. -/
def coeff (a : Spec (CommRingCat.of A) ⟶ Patch ℂ) :=
  (Spec.preimage (a ≫ emb)).hom

theorem coeff_map (a : Spec (CommRingCat.of A) ⟶ Patch ℂ) :
    Spec.map (CommRingCat.ofHom (coeff a)) = a ≫ emb :=
  Spec.map_preimage _

theorem coeff_ground (a : Spec (CommRingCat.of A) ⟶ Patch ℂ) :
    a ≫ base = Spec.map (CommRingCat.ofHom ((coeff a).comp Polynomial.C)) := by
  change a ≫ (emb ≫ linePolynomialChart ℂ false) ≫ axis = _
  rw [Category.assoc, linePolynomialChart_ground, ← Category.assoc, ← coeff_map,
    ← Spec.map_comp]
  rfl

theorem patch_ext {a b : Spec (CommRingCat.of A) ⟶ Patch ℂ}
    (hg : a ≫ base = b ≫ base) (hv : coeff a X = coeff b X) : a = b := by
  rw [coeff_ground, coeff_ground] at hg
  have h : coeff a = coeff b :=
    Polynomial.ringHom_ext' (congrArg CommRingCat.Hom.hom (Spec.map_injective hg)) hv
  apply (cancel_mono emb).mp
  rw [← coeff_map, ← coeff_map, h]

theorem coeff_comp {B : Type} [CommRing B] (φ : A →+* B)
    (a : Spec (CommRingCat.of A) ⟶ Patch ℂ) :
    coeff (Spec.map (CommRingCat.ofHom φ) ≫ a) = φ.comp (coeff a) := by
  apply_fun fun f => Spec.map (CommRingCat.ofHom f)
  · dsimp only
    rw [coeff_map, Category.assoc, ← coeff_map]
    rw [← Spec.map_comp]
    rfl
  intro f g e
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

end WP.AlgebraicGeometry.MarkedCurves.FourChart
