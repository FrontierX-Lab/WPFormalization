import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedCaps

/-! Explicit coordinates of the two transition maps from the first chart. -/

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


theorem move (k : Fin 3) (hx : x ∈ locus) (h : x 0 ≠ 0) (hy : y ∈ locus)
    (he : ![x 0, (x 0)⁻¹, 1 - x 0] k = y 0) :
    Nonempty (system.curve (label 0) x ⟶ system.curve (label k) y) := by
  obtain ⟨z, hz, hc⟩ := common_point (x 0) h hx
  have hx' := specializes z hc 0 hx (by rw [coordinate_table,hz];rfl)
  have hy' := specializes z hc k hy (by rw [coordinate_table,hz];exact he)
  refine ⟨isoOfEq ?_⟩
  unfold parameter
  rw [which_label,which_label,← hx',← hy',Category.assoc,Category.assoc]
  exact congrArg (z ≫ ·) ((GlobalConormal.commonBaseMap_triangle ℂ 0).trans
    (GlobalConormal.commonBaseMap_triangle ℂ k).symm)

theorem move_value (k : Fin 3) (hk : k ≠ 0) (hx : x ∈ locus) (hy : y ∈ locus)
    (a : system.curve (label 0) x ⟶ system.curve (label k) y) :
    ![x 0, (x 0)⁻¹, 1 - x 0] k = y 0 := by
  obtain ⟨z,hs,ht⟩ := overlap_point (by rw [which_label,which_label]; exact hk.symm)
    (parameter_eq hx hy a)
  rw [which_label] at hs ht
  have he : baseValue z = x 0 := param_value z _ hs hx
  have h := param_value z _ ht hy
  rwa [coordinate_table,he] at h

theorem model_norm (x : Model 1) : ‖x‖ = ‖x 0‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) (norm_le_pi_norm x 0)
  intro j
  rw [Subsingleton.elim j (0 : Fin 1)]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
