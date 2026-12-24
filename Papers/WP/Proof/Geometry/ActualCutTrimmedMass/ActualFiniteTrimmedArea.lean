import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmedPrimitiveCollars
import Papers.WP.Proof.Topology.ActualMarkedCutAreaEuler

/-! Actual finite unions of physical collars. The remaining set lies in the
same original cut complement; its total mass loses at most two b per cut. -/

noncomputable section

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma]

def actualRemovedCollars (F : Finset (Classes.Primitive Gamma)) (b : ℝ) :
    Set (OrbitSurface Gamma) := ⋃ c ∈ F, actualPrimitiveTrimmingCollar Gamma c b

def actualTrimmedAmbient (F : Finset (Classes.Primitive Gamma)) (b : ℝ) :
    Set (OrbitSurface Gamma) := (actualRemovedCollars Gamma F b)ᶜ

theorem actualRemovedCollars_open (F : Finset (Classes.Primitive Gamma)) (b : ℝ) :
    IsOpen (actualRemovedCollars Gamma F b) :=
  isOpen_iUnion fun c => isOpen_iUnion fun _ => actualPrimitiveTrimmingCollar_open Gamma c b

theorem actualTrimmedAmbient_measurable (F : Finset (Classes.Primitive Gamma)) (b : ℝ) :
    MeasurableSet (actualTrimmedAmbient Gamma F b) :=
  (actualRemovedCollars_open Gamma F b).measurableSet.compl

theorem actual_primitive_trace_subset_trimmed_collar (c : Classes.Primitive Gamma)
    (b : ℝ) (hb : Classes.length Gamma c < b) :
    Classes.trace Gamma c ⊆ actualPrimitiveTrimmingCollar Gamma c b := by
  intro p hp
  change infDist p (Classes.trace Gamma c) < _
  rw [infDist_zero_of_mem hp]
  exact physicalTrimmingRadius_pos _ b (Classes.length_pos Gamma c) hb

theorem actual_trimmed_ambient_subset_cut_complement
    (F : Finset (Classes.Primitive Gamma)) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) :
    actualTrimmedAmbient Gamma F b ⊆ GlobalFactory.complement Gamma F := by
  intro p hp hcut
  rcases hcut with ⟨c, hc, hpc⟩
  exact hp (mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc,
    actual_primitive_trace_subset_trimmed_collar Gamma c b (hb c hc) hpc⟩⟩)

variable [IsCancelSMul Gamma ℍ]

theorem actual_trimmed_primitive_collar_area_le (c : Classes.Primitive Gamma)
    (hi : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (b : ℝ) (hb : Classes.length Gamma c < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    OrbitSurface.area Gamma (actualPrimitiveTrimmingCollar Gamma c b) ≤
      ENNReal.ofReal (2 * b) := by
  rw [actual_trimmed_primitive_collar_area Gamma c hi b hb hsmall]
  apply ENNReal.ofReal_le_ofReal
  have h := physical_trimmed_half_area_le (Classes.length Gamma c) b
    (Classes.length_pos Gamma c) hb.le
  rw [physical_trimmed_half_area_eq _ b (Classes.length_pos Gamma c) hb.le] at h
  linarith

theorem actual_removed_collars_area_le (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    OrbitSurface.area Gamma (actualRemovedCollars Gamma F b) ≤
      (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * b) := by
  calc
    _ ≤ ∑ c ∈ F, OrbitSurface.area Gamma (actualPrimitiveTrimmingCollar Gamma c b) :=
      measure_biUnion_finset_le F _
    _ ≤ ∑ _c ∈ F, ENNReal.ofReal (2 * b) := Finset.sum_le_sum fun c hc =>
      actual_trimmed_primitive_collar_area_le Gamma c (hs c hc) b (hb c hc) hsmall
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

theorem actual_trimmed_total_mass_lower (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    OrbitSurface.area Gamma univ ≤ OrbitSurface.area Gamma (actualTrimmedAmbient Gamma F b) +
      (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * b) := by
  have he := measure_add_measure_compl
    (μ := OrbitSurface.area Gamma) (actualRemovedCollars_open Gamma F b).measurableSet
  rw [← he, add_comm]
  simpa only [actualTrimmedAmbient, add_comm] using
    add_le_add_left (actual_removed_collars_area_le Gamma F hs b hb hsmall)
      (OrbitSurface.area Gamma (actualTrimmedAmbient Gamma F b))

end WP.V5.Stage1.FermiCollar
