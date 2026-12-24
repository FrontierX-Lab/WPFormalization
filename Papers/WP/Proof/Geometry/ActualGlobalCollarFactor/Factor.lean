import Papers.WP.Proof.Geometry.ActualRelativeCollar.AreaDensity
import Papers.WP.Proof.Geometry.ActualModifiedArea.Measure

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.GlobalCollarFactor
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open Axial Axial.Classification FreeLoops
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.CollarInflation
open WP.V5.Spectral.RelativeCollar WP.V5.Spectral.ModifiedArea WP.V5.Spectral.UniformCusps
open WP.V5.Stage1.FermiCollar Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold BigOperators
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- The actual finite collar multiplier. Disjointness below proves this
is precisely the required single local factor on every modified collar. -/
def globalFactor (q : OrbitSurface C.lift.group) : ℝ :=
  1 + ∑ c ∈ sourceShortClasses C, (relativeFactor C c q - 1)

lemma globalFactor_ge_one (q : OrbitSurface C.lift.group) : 1 ≤ globalFactor C q := by
  have hs : 0 ≤ ∑ c ∈ sourceShortClasses C, (relativeFactor C c q - 1) :=
    Finset.sum_nonneg (fun c _ => sub_nonneg.mpr (relativeFactor_ge_one C c q))
  exact le_add_of_nonneg_right hs

lemma globalFactor_positive (q : OrbitSurface C.lift.group) : 0 < globalFactor C q :=
  lt_of_lt_of_le (by norm_num) (globalFactor_ge_one C q)

lemma globalFactor_smooth :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞) (globalFactor C) := by
  apply contMDiff_const.add
  apply ContMDiff.sum
  intro c hc
  exact (relativeFactor_smooth C c
    ((mem_allShortClasses C.lift.group (source_actual_area_finite C) c).mp hc)).sub contMDiff_const

lemma globalFactor_eq_single (c : Classes.Primitive C.lift.group)
    (hc : c ∈ sourceShortClasses C) (q : OrbitSurface C.lift.group)
    (hq : q ∈ classBufferedRegion C.lift.group c) : globalFactor C q = relativeFactor C c q := by
  classical
  have hs : ∑ d ∈ sourceShortClasses C, (relativeFactor C d q - 1) = relativeFactor C c q - 1 := by
    apply Finset.sum_eq_single c
    · intro d hd hdc
      have hdis := all_short_buffers_pairwise_disjoint C.lift.group (source_actual_area_finite C)
        c d hc hd hdc.symm
      have hout : q ∉ classBufferedRegion C.lift.group d := fun h => Set.disjoint_left.mp hdis hq h
      rw [relativeFactor_eq_one_outside C d q hout,sub_self]
    · exact fun hnot => False.elim (hnot hc)
  rw [globalFactor,hs]
  ring

lemma globalFactor_eq_one_outside (q : OrbitSurface C.lift.group)
    (hq : ∀c ∈ sourceShortClasses C, q ∉ classBufferedRegion C.lift.group c) : globalFactor C q = 1 := by
  have hs : ∑ c ∈ sourceShortClasses C, (relativeFactor C c q - 1) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    rw [relativeFactor_eq_one_outside C c q (hq c hc),sub_self]
  rw [globalFactor,hs,add_zero]

/-- The same finite collar modification is exactly unchanged on EVERY
original cusp tail, for every source label and all depths at most 1/4. -/
theorem globalFactor_eq_one_on_original_cusp (e : ℝ) (he : 0 < e) (hes : e ≤ 1/4)
    (j : Fin C.atlas.count) (q : OrbitSurface C.lift.group)
    (hq : q ∈ range (uniformTail C j e he)) : globalFactor C q = 1 := by
  apply globalFactor_eq_one_outside C q
  intro c hc hbuf
  have hdis := actual_short_buffer_cusp_disjoint C.lift.group c
    ((mem_allShortClasses C.lift.group (source_actual_area_finite C) c).mp hc)
    (C.atlas.generator j) (generator_abs_trace C j) (generator_primitive C j).1 e hes
  rw [uniform_tail_range] at hq
  exact Set.disjoint_left.mp hdis hbuf hq

/-- Local finiteness and support are produced by the COMPLETE original
finite catalogue. No common radius, packing count or new geometry field
is required for this actual global smooth factor. -/
theorem globalFactor_sub_one_hasCompactSupport :
    HasCompactSupport (fun q => globalFactor C q - 1) := by
  have h : HasCompactSupport (fun q => ∑ c ∈ sourceShortClasses C, (relativeFactor C c q - 1)) := by
    have hs : HasCompactSupport (∑ c ∈ sourceShortClasses C, (fun q => relativeFactor C c q - 1)) :=
      HasCompactSupport.finset_sum (fun c hc => relativeFactor_sub_one_hasCompactSupport C c
        ((mem_allShortClasses C.lift.group (source_actual_area_finite C) c).mp hc))
    convert hs using 1
    funext q
    simp only [Finset.sum_apply]
  convert h using 1
  funext q
  simp only [globalFactor,add_sub_cancel_left]
end WP.V5.Spectral.GlobalCollarFactor
