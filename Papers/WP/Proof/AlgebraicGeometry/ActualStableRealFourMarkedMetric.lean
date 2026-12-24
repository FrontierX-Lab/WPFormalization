import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedTables
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedConnection

/-! The Fubini-Study metric on the conormal of the zeroth ordered section. -/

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

open WP.Geometry.FubiniStudy

def weight (k : Fin 3) (u : ℂ) := frameWeight (if k = 2 then 1 - u else u)

theorem weight_smooth (k : Fin 3) : ContDiff ℝ ∞ (weight k) := by
  unfold weight
  by_cases h : k = 2
  · simp only [h,ite_true]
    exact frameWeight_contDiff.comp (contDiff_const.sub contDiff_id)
  simp only [h,ite_false]
  exact frameWeight_contDiff

theorem weight_table (z : Point (K₀)) (k : Fin 3) :
    weight k (ev z (parameterValue ℂ k)) = ‖ratio z k‖ ^ 2 * frameWeight (baseValue z) := by
  rw [coordinate_table,ratio_table]
  fin_cases k
  · simp [weight]
  · simpa [weight] using frameWeight_inverse_chart (baseValue z) (base_live z)
  · simp [weight]

theorem weight_change (hx : x ∈ locus) (hy : y ∈ locus)
    (a : system.curve i x ⟶ system.curve j y) :
    weight (which i) (x 0) = Complex.normSq (scalarOf a 0) * weight (which j) (y 0) := by
  by_cases h : which i = which j
  · have e := coordinate_unique h hx hy a
    rw [same_coefficient a 0 h e, h,e,Complex.normSq_one,one_mul]
  obtain ⟨z,hs,ht⟩ := overlap_point h (parameter_eq hx hy a)
  rw [← param_value z _ hs hx, ← param_value z _ ht hy, weight_table, weight_table,
    Complex.normSq_eq_norm_sq, ← mul_assoc, ← mul_pow, ← norm_mul,scalar_ratio a z hs ht]

def metric (R : system.Pairs) : Hermitian.Metric (line R 0) where
  normSq i x := weight (which i) (x 0)
  positive _ _ _ := frameWeight_pos _
  smooth i := ((weight_smooth (which i)).comp (contDiff_apply ℝ ℂ (0 : Fin 1))).contDiffOn
  compatible b x hx := by
    have hl := b.branch.left x hx
    have hr := b.branch.right x hx
    have h₁ := b.branch.source hx
    have h₂ := b.branch.target (b.branch.change.map_source hx)
    obtain ⟨e, he⟩ := exists_iso_of_point h₁ h₂ hl hr
    have hc : (line R 0).changeFrame b x = scalarOf (P := system) e 0 :=
      ((Pieces.marked R).changeFrame_eq 0 (Pieces.frames R 0) b hx).trans
        (factor_point h₁ h₂ e he 0)
    rw [hc]
    exact weight_change h₁ h₂ e

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
