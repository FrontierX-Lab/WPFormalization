import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedDualCoordinates
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! The nodal chart has a lift through its origin only at the constant infinitesimal parameter. -/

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

/-- The chart on which the family has equation xy = t. -/
def nodeChart : Z ⟶ ProjectiveSmoothing.totalScheme ℂ :=
  (ProjectiveSmoothing.zChartAffineIso ℂ).inv ≫ (ProjectiveSmoothing.zChart ℂ).ι

instance : IsOpenImmersion nodeChart := by
  unfold nodeChart
  infer_instance

theorem nodeChart_proj : nodeChart ≫ q = Spec.map (CommRingCat.ofHom (param).toRingHom) := by
  rw [nodeChart, Category.assoc, ProjectiveSmoothing.zChartAffineIso_base]

private def originHom (b : D₀ ⟶ Patch ℂ) : Polynomial (Polynomial ℂ) →+* K[ε] :=
  ((coeff b).comp Polynomial.C).comp
    ((Polynomial.evalRingHom (0 : ℂ)).comp (Polynomial.evalRingHom (0 : Polynomial ℂ)))

private theorem origin_x (b : D₀ ⟶ Patch ℂ) : originHom b (innerX ℂ) = 0 := by
  simp [originHom, innerX]

private theorem origin_y (b : D₀ ⟶ Patch ℂ) : originHom b (outerY ℂ) = 0 := by
  simp [originHom, outerY]

/-- Simultaneous vanishing of both coordinates defines the origin in the constant family. -/
def originPoint (b : D₀ ⟶ Patch ℂ) : D₀ ⟶ Z :=
  Spec.map (CommRingCat.ofHom (originHom b))

theorem origin_proj {b : D₀ ⟶ Patch ℂ} (hb : coeff b X = 0) :
    originPoint b ≫ nodeChart ≫ q = b ≫ emb := by
  rw [nodeChart_proj, originPoint, ← coeff_map, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change originHom b ((param) (Polynomial.C c)) = _
    rw [NodeSmoothing.parameterMap, Polynomial.aeval_C]
    change originHom b (Polynomial.C (Polynomial.C c)) = _
    simp [originHom]
  change originHom b ((param) X) = coeff b X
  rw [NodeSmoothing.parameterMap_X, map_mul, origin_x, zero_mul, hb]

theorem node_parameter_zero {a b : D₀ ⟶ Patch ℂ} (v : D₀ ⟶ Z)
    (hv : v ≫ nodeChart ≫ q = a ≫ emb)
    (he : red ≫ v = red ≫ originPoint b) : coeff a X = 0 := by
  let ψ := (Spec.preimage v).hom
  have hw : Spec.map (CommRingCat.ofHom ψ) = v := Spec.map_preimage _
  rw [← hw, originPoint, ← Spec.map_comp, ← Spec.map_comp] at he
  have ht (r : Polynomial (Polynomial ℂ)) : (ψ r).fst = (originHom b r).fst :=
    congrArg (fun f => CommRingCat.Hom.hom f r) (Spec.map_injective he)
  rw [← hw, nodeChart_proj, ← coeff_map, ← Spec.map_comp] at hv
  have hg : ψ ((param) X) = coeff a X :=
    congrArg (fun f => CommRingCat.Hom.hom f X) (Spec.map_injective hv)
  rw [← hg, NodeSmoothing.parameterMap_X, map_mul]
  apply infinitesimal_zero
  · rw [ht, origin_x]
    rfl
  rw [ht, origin_y]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.FourChart
