import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalReturnDetection

/-! Unweight labelled cuffs and both types of two-cut contributions on the physical spaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

theorem boundaryGap_factor (x y t : ℝ) :
    fourMarkedBoundaryGap x y t = x * fourMarkedNormalizedGap x y t := by
  by_cases h : x = 0
  · subst x
    rw [fourMarkedBoundaryGap_eq_gapLogarithms,zero_mul,neg_zero]
    ring
  rw [fourMarkedNormalizedGap,ite_eq_right h,mul_div_cancel₀ _ h]

def oneCutVolume (g : ℕ) (x : ℝ) (L : List ℝ) (j : Fin L.length) :=
  ∫ t, t * fourMarkedNormalizedGap x (L.get j) t *
    (volumeAt (g,t :: L.eraseIdx j.val)).toReal ∂Leading.ray

def loopCutVolume (g : ℕ) (x : ℝ) (L : List ℝ) :=
  if g = 0 then (0 : ℝ) else
    ∫ t, ∫ s, t * s * fourMarkedNormalizedGap x 0 (t + s) *
      (volumeAt (g-1,t :: s :: L)).toReal ∂Leading.ray ∂Leading.ray

def splitCutVolume (g k : ℕ) (p : ℕ → Bool) (x : ℝ) (L : List ℝ) :=
  ∫ t, ∫ s, t * s * fourMarkedNormalizedGap x 0 (t + s) *
    (volumeAt (k,t :: choose p L)).toReal *
    (volumeAt (g-k,s :: choose (fun i => !p i) L)).toReal ∂Leading.ray ∂Leading.ray

theorem physicalCuff_scale (g : ℕ) (x : ℝ) (L : List ℝ) (j : Fin L.length) :
    rawCuff g j.val x L = (x :: L).prod * oneCutVolume g x L j := by
  rw [rawCuff,oneCutVolume,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [boundaryGap_factor,← volumeAt_mass,List.prod_cons,List.prod_cons,erase_prod L j.val j.isLt,
    getElem!_pos L j.val j.isLt,List.get_eq_getElem]
  ring

theorem physicalLoop_scale {g : ℕ} (hg : 0 < g) (x : ℝ) (L : List ℝ) :
    rawLoop g x L = (x :: L).prod * loopCutVolume g x L := by
  rw [rawLoop,rawInterior,loopCutVolume,ite_eq_right hg.ne',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [boundaryGap_factor,← volumeAt_mass,List.prod_cons,List.prod_cons,List.prod_cons]
  ring

theorem physicalSplit_scale (g k : ℕ) (p : ℕ → Bool) (x : ℝ) (L : List ℝ) :
    rawParts g k p x L = (x :: L).prod * splitCutVolume g k p x L := by
  rw [rawParts,rawInterior,splitCutVolume,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [boundaryGap_factor,← volumeAt_mass,← volumeAt_mass,List.prod_cons,List.prod_cons,
    List.prod_cons,choose_prod p L]
  ring


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
