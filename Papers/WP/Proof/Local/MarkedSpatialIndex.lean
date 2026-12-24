import Papers.WP.Proof.Local.MarkedSpatialAllWords

/-! Gaussian comparison at arbitrary word-dependent indices of the
original spatial coordinate sequence. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

open _root_.Classical in
def ranked (w : Word) (i : ℕ) : List ℕ :=
  if h : ReadsProjectedOffspringWord Prod.fst 1 w 0 then
    ((decode w h).choose.cylinder.rankPaths[i]?).getD [] else []

theorem ranked_code (s : MarkedSpatialShape) (i : ℕ) :
    ranked s.code i = (s.cylinder.rankPaths[i]?).getD [] := by
  rw [ranked,dite_eq_left s.complete,code_injective (decode s.code s.complete).choose_spec]

theorem ranked_mem (s : MarkedSpatialShape) (i : ℕ) :
    ranked s.code i ∈ s.cylinder.rankPaths := by
  rw [ranked_code]
  by_cases h : i < s.cylinder.rankPaths.length
  · rw [List.getElem?_eq_getElem h]
    exact List.getElem_mem h
  rw [List.getElem?_eq_none (le_of_not_gt h)]
  cases s with
  | node m q => simp [cylinder,rankPaths]

theorem ranked_label (t : OrdinaryExplorationTree) (s : MarkedSpatialShape)
    (h : ordinaryMarkedWordReadout t.val.val = s.code) (i : ℕ) :
    (ordinarySpatialCoordinates t.val.val).2.2 i =
      ordinarySpatialRankLabel (ranked (ordinaryMarkedWordReadout t.val.val) i) t.val.val := by
  rw [h, ranked_code,s.actual_rank_label t h]

variable {J : Type} [Fintype J]

def rankDiff (b : Word → J → ℝ) (i : Word → J → ℕ) (z : Word → ℂ)
    (t : FiniteTree) : ℂ :=
  let w := ordinaryMarkedWordReadout t
  z w * (Complex.exp (Complex.I * ((∑ j, b w j *
    (ordinarySpatialCoordinates t).2.2 (i w j) : ℝ) : ℂ)) -
      (Real.exp (-(quadratic (b w) (sharedKernel (fun j => ranked w (i w j))) / 2)) : ℂ))

theorem rankDiff_integral (N : ℕ) (b : Word → J → ℝ) (i : Word → J → ℕ) (z : Word → ℂ) :
    (∫ t, rankDiff b i z t ∂ChildLaw.conditionedChild N) =
      ∫ t, weightedDiff b (fun w j => ranked w (i w j)) z t ∂ChildLaw.conditionedChild N := by
  apply integral_congr_ae
  filter_upwards [ae_actual_shape N] with t ht
  obtain ⟨⟨u,rfl⟩,s,hs,_⟩ := ht
  simp only [rankDiff,weightedDiff,phaseDiff,pathLinearCombination,ranked_label u s hs.symm]

theorem original_ranked_gaussian (L : ℝ)
    (b : ℕ → Word → J → ℝ) (i : ℕ → Word → J → ℕ) (z : ℕ → Word → ℂ)
    (hz : ∀ N w, ‖z N w‖ ≤ 1)
    (hb : ∀ᶠ N in atTop, ∀ w, normSum (b N w) ≤ L / (N : ℝ) ^ ((1 : ℝ) / 4)) :
    Tendsto (fun N => ∫ t, rankDiff (b N) (i N) (z N) t ∂ChildLaw.conditionedChild N)
      atTop (𝓝 0) := by
  simp_rw [rankDiff_integral]
  exact original_all_words L b _ z hz hb fun N s _ j => s.ranked_mem (i N s.code j)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
