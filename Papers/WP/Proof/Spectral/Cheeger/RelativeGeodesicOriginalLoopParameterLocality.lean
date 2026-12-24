import Papers.WP.Proof.External.ShortLoopStraighteningGeometry
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Order.Floor.Ring

/-! Near a point of an embedded original loop all of its trace comes
from a single original parameter arc, including at the seam. -/

noncomputable section
set_option autoImplicit false
open Function Set
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

private theorem simple_original_periodic_loop_fiber {X : Type*} [TopologicalSpace X]
    {f : ClosedLoop X} (hf : f.Simple) (p : ℝ → X) (hp : Function.Periodic p 1)
    (hOrigin : ∀ u : unitInterval, p u.val = f.map u) {s t : ℝ} (hst : p s = p t) :
    ∃ z : ℤ, s - t = z := by
  have hPeriod (u : ℝ) : p u = p (Int.fract u) := by
    have h := hp.zsmul ⌊u⌋ (Int.fract u)
    have hz : (⌊u⌋ : ℤ) • (1 : ℝ) = (⌊u⌋ : ℝ) := by simp
    rw [hz,Int.fract_add_floor] at h
    exact h
  let R (u : ℝ) : unitInterval :=
    ⟨Int.fract u,Int.fract_nonneg u,(Int.fract_lt_one u).le⟩
  have hR (u : ℝ) : R u ∈ Ico (0 : unitInterval) 1 :=
    ⟨(R u).property.1,Int.fract_lt_one u⟩
  have hEq : f.map (R s) = f.map (R t) := by
    rw [← hOrigin,← hOrigin]
    exact (hPeriod s).symm.trans (hst.trans (hPeriod t))
  exact Int.fract_eq_fract.mp (congrArg Subtype.val (hf (hR s) (hR t) hEq))

/-- Two written parameters of the same simple original periodic loop
differ by an integer whenever their projected point is the same. -/
theorem original_simple_periodic_loop_parameter_difference {X : Type*} [TopologicalSpace X]
    {f : ClosedLoop X} (hf : f.Simple) (p : ℝ → X) (hp : Function.Periodic p 1)
    (hOrigin : ∀ u : unitInterval, p u.val = f.map u) {s t : ℝ} (hst : p s = p t) :
    ∃ z : ℤ, s - t = z :=
  simple_original_periodic_loop_fiber hf p hp hOrigin hst

/-- The local trace of a simple periodic loop is given by any prescribed
open parameter interval about the original point after shrinking its
ambient neighborhood. No special case is needed at the seam. -/
theorem original_simple_loop_trace_from_local_parameters
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : ClosedLoop X) (hf : f.Simple) (p : ℝ → X) (hp : Function.Periodic p 1)
    (hContinuous : Continuous p) (hOrigin : ∀ u : unitInterval, p u.val = f.map u)
    (t : ℝ) (V : Set ℝ) (hV : IsOpen V) (ht : t ∈ V) :
    ∃ W : Set X, IsOpen W ∧ p t ∈ W ∧ f.trace ∩ W = p '' V ∩ W := by
  let I := Icc (t - 1/2) (t - 1/2 + 1)
  let F := p '' (I \ V)
  let W := Fᶜ
  have hRange : range p = f.trace := by
    rw [← hp.image_Icc zero_lt_one 0]
    simp only [zero_add]
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,(hOrigin ⟨u,hu⟩).symm⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u.val,u.property,hOrigin u⟩
  have hIP : p '' I = range p := hp.image_Icc zero_lt_one (t - 1/2)
  have hF : IsClosed F := ((isCompact_Icc.diff hV).image hContinuous).isClosed
  have hNot : p t ∉ F := by
    rintro ⟨s,⟨hsI,hsV⟩,he⟩
    obtain ⟨z,hz⟩ := simple_original_periodic_loop_fiber hf p hp hOrigin he
    have hLow : (-1 : ℤ) < z := by
      exact_mod_cast (show (-1 : ℝ) < (z : ℝ) by linarith [hsI.1,hz])
    have hHigh : z < (1 : ℤ) := by
      exact_mod_cast (show (z : ℝ) < (1 : ℝ) by linarith [hsI.2,hz])
    have hz0 : z = 0 := by omega
    rw [hz0,Int.cast_zero,sub_eq_zero] at hz
    exact hsV (hz.symm ▸ ht)
  refine ⟨W,hF.isOpen_compl,hNot,?_⟩
  rw [← hRange,← hIP]
  refine subset_antisymm ?_ ?_
  · rintro x ⟨⟨u,hu,rfl⟩,hx⟩
    refine ⟨⟨u,?_ ,rfl⟩,hx⟩
    by_contra! hNotV
    exact hx ⟨u,⟨hu,hNotV⟩,rfl⟩
  · rintro x ⟨⟨u,_,rfl⟩,hx⟩
    refine ⟨?_,hx⟩
    rw [hIP]
    exact ⟨u,rfl⟩

end WP.Spectral.RelativeGeodesic
