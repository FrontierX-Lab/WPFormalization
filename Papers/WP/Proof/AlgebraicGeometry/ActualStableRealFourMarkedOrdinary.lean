import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedCommon

/-! Moving a nonspecial orbit to the first affine patch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ThreePatchBase
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "axis" => lineStructureMorphism ℂ
local notation "model" => globalFourMarkedStableFamily ℂ
local notation "X" => projectiveLine ℂ

open OriginalMarkedCartier
local notation "A" => Spec (CommRingCat.of (markedBaseRing ℂ))
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
local notation "baseMap" => Spec.map (CommRingCat.ofHom
  (algebraMap (Polynomial ℂ) (markedBaseRing ℂ)))

open WP.Geometry.IntrinsicConormalMatching.Coherence WP.Geometry.SectionConormal
open Pieces
variable {i j : Index copies} {x y : Model 1}

local notation "J" => Scheme.Modules.pullbackComp
local notation "morph" => commonToLine ℂ
local notation "piece" => GlobalConormal.commonBaseMap ℂ
local notation "K₀" => ThreePatchBase.Common ℂ

open SmoothParameterChanges

local notation "B" => SmoothParameterChanges.BaseRing ℂ


theorem ordinary_coordinate (k : Fin 3) (u : ℂ) (hu : u ≠ 0) (hv : u ≠ 1) :
    ∃ t : ℂ, t ≠ 0 ∧ t ≠ 1 ∧ ![t,t⁻¹,1-t] k = u := by
  fin_cases k
  · exact ⟨u,hu,hv,rfl⟩
  · exact ⟨u⁻¹, inv_ne_zero hu, by simpa using hv, inv_inv _⟩
  · exact ⟨1-u,sub_ne_zero.mpr hv.symm, by simpa using hu, sub_sub_cancel _ _⟩

theorem ordinary (i : Index copies) (hx : x ∈ locus) (hn : x ≠ 0) :
    ∃ y : Model 1, y ∈ locus ∧ Nonempty (system.curve i x ⟶ system.curve (label 0) y) := by
  have h : x 0 ≠ 0 := by
    intro he
    apply hn
    funext j
    rw [Subsingleton.elim j 0]
    exact he
  obtain ⟨t, ht, ht', hk⟩ := ordinary_coordinate (which i) (x 0) h hx
  obtain ⟨z, he, hc⟩ := common_point t ht ht'
  let y : Model 1 := fun _ => t
  have hy : y ∈ locus := ht'
  have hx' := specializes z hc (which i) hx (by rw [coordinate_table, he]; exact hk)
  have hy' := specializes z hc (which (label 0)) hy (by rw [which_label,coordinate_table,he]; rfl)
  refine ⟨y,hy,⟨isoOfEq ?_⟩⟩
  unfold parameter
  rw [← hx',← hy',Category.assoc,Category.assoc]
  exact congrArg (z ≫ ·) ((GlobalConormal.commonBaseMap_triangle ℂ (which i)).trans
    (GlobalConormal.commonBaseMap_triangle ℂ (which (label 0))).symm)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
