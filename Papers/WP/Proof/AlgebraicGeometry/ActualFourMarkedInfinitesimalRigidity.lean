import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedSmoothDualTest
import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedOriginTest
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! Infinitesimal rigidity of the actual four-marked chart, including the boundary. -/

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

local notation "Z" => Spec (CommRingCat.of (Polynomial (Polynomial ℂ)))
local notation "q" => ProjectiveSmoothing.structureMorphism ℂ
local notation "p" => ProjectiveMarkedSmoothing.structureMorphism ℂ
local notation "inc" => ProjectiveMarkedSmoothing.toTotal ℂ
local notation "param" => NodeSmoothing.parameterMap ℂ

private theorem origin_section (b : D₀ ⟶ Patch ℂ) (hb : coeff b X = 0) :
    ∃ r : D₀ ⟶ BaseChangedFamily ℂ b, r ≫ familyProjection ℂ b = 𝟙 _ ∧
      r ≫ familyToOriginal ℂ b ≫ inc = originPoint b ≫ nodeChart := by
  have hc : (originPoint b ≫ nodeChart) ≫ q = b ≫ emb := by
    rw [Category.assoc, origin_proj hb]
  let s := pullback.lift (originPoint b ≫ nodeChart) b hc
  have hs : s ≫ p = 𝟙 _ ≫ b := by
    rw [Category.id_comp]
    exact pullback.lift_snd _ _ _
  refine ⟨pullback.lift s (𝟙 _) hs, pullback.lift_snd _ _ _, ?_⟩
  rw [familyToOriginal, pullback.lift_fst_assoc]
  exact pullback.lift_fst _ _ _

private theorem node_factor {b : D₀ ⟶ Patch ℂ} (v : D₀ ⟶ ProjectiveSmoothing.totalScheme ℂ)
    (he : red ≫ v = red ≫ originPoint b ≫ nodeChart) :
    ∃ w : D₀ ⟶ Z, w ≫ nodeChart = v ∧ red ≫ w = red ≫ originPoint b := by
  have hs : Set.range v ⊆ Set.range nodeChart := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := dual_surjective z
    exact ⟨originPoint b ((red) x), (congrArg (fun f => f x) he).symm⟩
  refine ⟨IsOpenImmersion.lift nodeChart v hs, IsOpenImmersion.lift_fac _ _ _, ?_⟩
  apply (cancel_mono nodeChart).mp
  rw [Category.assoc, IsOpenImmersion.lift_fac, he, Category.assoc]

private theorem section_proj {a : D₀ ⟶ Patch ℂ} (w : D₀ ⟶ BaseChangedFamily ℂ a)
    (hw : w ≫ familyProjection ℂ a = 𝟙 _) :
    (w ≫ familyToOriginal ℂ a ≫ inc) ≫ q = a ≫ emb := by
  have he : inc ≫ q = p ≫ emb := pullback.condition
  have hf : familyToOriginal ℂ a ≫ p = familyProjection ℂ a ≫ a := pullback.condition
  rw [Category.assoc, Category.assoc, he, ← Category.assoc (familyToOriginal ℂ a),
    hf, Category.assoc, ← Category.assoc, hw, Category.id_comp]

/-- A comparison to the constant family maps its singular section to a lift
of the same node. In xy = t both coordinates of that lift reduce to zero. -/
theorem node_rigid (a b : D₀ ⟶ Patch ℂ) (h : red ≫ b = red ≫ a)
    (hb : coeff b X = 0)
    (e : MarkedFamilyIso (familyProjection ℂ b) (familyProjection ℂ a)
      (familyMark ℂ b) (familyMark ℂ a)) : coeff a X = 0 := by
  obtain ⟨r, hr, hs⟩ := origin_section b hb
  let v := (r ≫ e.iso.hom) ≫ familyToOriginal ℂ a ≫ inc
  have hv : v ≫ q = a ≫ emb := section_proj _ (by rw [Category.assoc, e.hom_over, hr])
  have hr' : (red ≫ r) ≫ familyProjection ℂ b = red := by
    rw [Category.assoc, hr, Category.comp_id]
  have hh := local_reduction_identity (red ≫ a ≫ base) b a red h e _ hr'
  have he : red ≫ v = red ≫ originPoint b ≫ nodeChart := by
    rw [← hs]
    have hd := congrArg (fun f => f ≫ inc) hh
    simpa only [v, Category.assoc] using hd
  obtain ⟨w, hw, he'⟩ := node_factor _ he
  apply node_parameter_zero w _ he'
  rw [← Category.assoc, hw, hv]

/-- Parameter rigidity holds on every closed fibre of the actual affine chart. -/
theorem dual_constant (π : Equiv.Perm (Fin 4)) (a : D₀ ⟶ Patch ℂ)
    (hg : a ≫ base = constant a ≫ base)
    (f : cartesianStableFamily (affineChart π) a ⟶
      cartesianStableFamily (affineChart π) (constant a)) : a = constant a := by
  by_cases h : (coeff a X).fst = 0
  · have hb : coeff (constant a) X = 0 := by rw [coeff_constant, h, map_zero]
    apply patch_ext hg
    exact (node_rigid a _ (constant_reduced a) hb (localComparison π _ _ f).symm).trans hb.symm
  exact smooth_constant π a h hg f

end WP.AlgebraicGeometry.MarkedCurves.FourChart
