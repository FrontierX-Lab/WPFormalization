import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNConnections

/-! Actual Chern connections on real charts from Hermitian metrics defined on smooth curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n


namespace SmoothCurves

local notation "R" => comparisons hr
local notation "C" => diagram (comparisons hr)
local notation "A" => Arrow (comparisons hr)

def valid (i : Idx) := (complexify d₀).symm ⁻¹' smoothOpen hr i

theorem valid_iff (i : Idx) (x : V) :
    complexify _ x ∈ valid hr i ↔ x ∈ smoothOpen hr i := by
  rw [valid,mem_preimage,ContinuousLinearEquiv.symm_apply_apply]

theorem valid_sub (i : Idx) : valid hr i ⊆ (C).chart i := by
  intro x hx
  have h : complexify d₀ ((complexify d₀).symm x) ∈ (C).chart i := hx.1
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h

theorem valid_open (i : Idx) : IsOpen (valid hr i) :=
  (smooth_open hr i).preimage (complexify d₀).symm.continuous

def complexAtlas : OpenSmoothChartArrows Idx A (Model d₀) where
  chart := valid hr
  chartOpen := valid_open hr
  source := (C).source
  target := (C).target
  overlap a := (C).overlap a ∩ valid hr ((C).source a)
  overlapOpen a := ((C).overlapOpen a).inter (valid_open hr _)
  overlapSub _ _ h := h.2
  arrow := (C).arrow
  mapsTo a x h := by
    let y := (complexify d₀).symm x
    have e : complexify d₀ y = x := (complexify d₀).apply_symm_apply _
    have h₁ : y ∈ (charts hr).C.overlap a := by
      change complexify d₀ y ∈ (C).overlap a
      rw [e]
      exact h.1
    have h₂ := (smooth_arrow hr a h₁).mp h.2
    change (complexify d₀).symm ((C).arrow a (complexify d₀ y)) ∈ smoothOpen hr _ at h₂
    rw [e] at h₂
    exact h₂
  smooth a := ((C).smooth a).mono inter_subset_left

def realAtlas : OpenSmoothChartArrows Idx A V where
  chart := smoothOpen hr
  chartOpen := smooth_open hr
  source := (charts hr).C.source
  target := (charts hr).C.target
  overlap a := (charts hr).C.overlap a ∩ smoothOpen hr ((charts hr).C.source a)
  overlapOpen a := ((charts hr).C.overlapOpen a).inter (smooth_open hr _)
  overlapSub _ _ h := h.2
  arrow := (charts hr).C.arrow
  mapsTo a _ h := (smooth_arrow hr a h.1).mp h.2
  smooth a := ((charts hr).C.smooth a).mono inter_subset_left

def coordinates : OpenSmoothChartMap (realAtlas hr) (complexAtlas hr) where
  onIndex := id
  onArrow := id
  onChart _ := complexify d₀
  mapsChart i x hx := (valid_iff hr i x).mpr hx
  smooth _ := (complexify d₀).contDiff.contDiffOn
  source_eq _ := rfl
  target_eq _ := rfl
  mapsOverlap _ _ h := ⟨h.1,(valid_iff hr _ _).mpr h.2⟩
  commutes _ _ _ := ((complexify d₀).apply_symm_apply _).symm

def line (M : OpenComplexLineFrames (diagram (comparisons hr))) :
    OpenComplexLineFrames (complexAtlas hr) where
  changeFrame := M.changeFrame
  smooth a := (M.smooth a).mono inter_subset_left
  nonzero a x h := M.nonzero a x h.1

def chern (M : OpenComplexLineFrames (diagram (comparisons hr)))
    (h : Hermitian.Metric (line hr M))
    (hol : ∀ a, AnalyticOnNhd ℂ (M.changeFrame a) ((C).overlap a)) :
    Interior hr ((changeMap R).pullbackLineFrames M) :=
  let D := (coordinates hr).pullbackLineConnection
    (h.connection (fun a x hx => a.branch.analytic x hx.1) (fun a x hx => hol a x hx.1))
  { localForm := D.localForm
    smooth := D.smooth
    changeLocal := fun a x hx hs => D.changeLocal a x ⟨hx,hs⟩ }

end SmoothCurves
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
