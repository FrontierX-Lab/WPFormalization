import Mathlib.Analysis.Convex.Extreme
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section
open Set Metric Topology

namespace WP.Geometry.FiniteHalfspaces

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A genuine finite intersection of affine closed halfspaces, in the whole ambient space. -/
def affineRegion (f : ι → E →ᴬ[ℝ] ℝ) : Set E := {x | ∀ i, f i x ≤ 0}

/-- The actual constraints whose supporting hyperplanes contain the point. -/
def activeConstraints (f : ι → E →ᴬ[ℝ] ℝ) (x : E) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => f i x = 0)

@[simp] theorem mem_activeConstraints (f : ι → E →ᴬ[ℝ] ℝ) (x : E) (i : ι) :
    i ∈ activeConstraints f x ↔ f i x = 0 := by
  classical
  simp [activeConstraints]

/-- Two extreme points with the same active constraints coincide.  Inactive constraints
remain strict for a small two-sided displacement along the line joining the points. -/
theorem extreme_eq_of_active_eq (f : ι → E →ᴬ[ℝ] ℝ) {x y : E}
    (hx : x ∈ (affineRegion f).extremePoints ℝ)
    (hactive : activeConstraints f x = activeConstraints f y) : x = y := by
  have hstrict : ∀ᶠ t : ℝ in 𝓝 0,
      ∀ i, f i x < 0 → f i (AffineMap.lineMap x y t) < 0 := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : f i x < 0
    · have hc : Continuous (fun t : ℝ => f i (AffineMap.lineMap x y t)) :=
        (f i).continuous.comp (ContinuousAffineMap.lineMap x y).continuous
      have he : ∀ᶠ t : ℝ in 𝓝 0, f i (AffineMap.lineMap x y t) < 0 :=
        hc.continuousAt.eventually (gt_mem_nhds (by simpa using hi))
      exact he.mono fun t ht _ => ht
    · exact Filter.Eventually.of_forall fun _ h => (hi h).elim
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hstrict
  let t : ℝ := r / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htp : t ∈ ball (0 : ℝ) r := by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    linarith
  have htm : -t ∈ ball (0 : ℝ) r := by simpa only [mem_ball, dist_zero_right,
    norm_neg] using htp
  have hmem : ∀ s ∈ ball (0 : ℝ) r, AffineMap.lineMap x y s ∈ affineRegion f := by
    intro s hs i
    by_cases hi : f i x = 0
    · have hiy : f i y = 0 := by
        apply (mem_activeConstraints f y i).mp
        rw [← hactive]
        exact (mem_activeConstraints f x i).mpr hi
      simp only [ContinuousAffineMap.apply_lineMap, hi, hiy,
        AffineMap.lineMap_apply_ring, mul_zero, add_zero, le_refl]
    · exact (hball s hs i (lt_of_le_of_ne (hx.1 i) hi)).le
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hseg : x ∈ openSegment ℝ (AffineMap.lineMap x y (-t))
      (AffineMap.lineMap x y t) := by
    simpa only [AffineMap.lineMap_apply_module', neg_smul, sub_eq_add_neg,
      add_comm] using mem_openSegment_sub_add (𝕜 := ℝ) x (t • (y - x))
  have he := hx.2 (hmem (-t) htm) (hmem t htp) hseg
  have hz : (-t) • (y - x) = 0 := by
    simpa only [AffineMap.lineMap_apply_module', add_sub_cancel_right, sub_self]
      using congrArg (fun z => z - x) he
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr ht.ne'))).symm

/-- Finiteness is proved, not supplied: extreme points inject into the finite set of
subsets of the actual finite constraint index.  Redundant/constant constraints are allowed. -/
theorem finite_extremePoints_affineRegion {κ : Type*} [Finite κ]
    (f : κ → E →ᴬ[ℝ] ℝ) :
    ((affineRegion f).extremePoints ℝ).Finite := by
  let := Fintype.ofFinite κ
  apply Set.Finite.of_injOn (f := activeConstraints f) (t := Set.univ)
    (fun _ _ => Set.mem_univ _)
  · intro x hx y _hy hxy
    exact extreme_eq_of_active_eq f hx hxy
  · exact Set.toFinite _

end WP.Geometry.FiniteHalfspaces
