import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Passing to the literal measured fundamental cell is a surjective
Hilbert isometry, including before zero-extending the pinched half-cell. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory

namespace WP.V5.Spectral.SchulzeExact

/-- The genuine one-to-one fundamental period map induces an onto
isometry on its physical L² space, with its original a.e. formula. -/
theorem exists_measured_period_hilbert_readout {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    (μ : Measure X) (ν : Measure Y) (V : Set X) (hV : MeasurableSet V)
    (q : X → Y) (hq : ContinuousOn q V) (hInj : InjOn q V) (hOnto : q '' V = univ)
    (hM : MeasurePreserving q (μ.restrict V) ν) :
    ∃ U : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (μ.restrict V), Function.Surjective U ∧
      ∀ f : Lp ℂ 2 ν, U f =ᵐ[μ.restrict V] f ∘ q := by
  let p (x : V) := q x.val
  have hIn : Function.Injective p := fun x y h => Subtype.ext (hInj x.property y.property h)
  have hOn : Function.Surjective p := by
    intro y
    obtain ⟨x,hx,hxy⟩ : y ∈ q '' V := by rw [hOnto]; trivial
    exact ⟨⟨x,hx⟩,hxy⟩
  have hEmb : MeasurableEmbedding p := by
    refine ⟨hIn,hM.measurable.comp measurable_subtype_coe,?_⟩
    intro S hS
    rw [show p = q ∘ (Subtype.val : V → X) from rfl,image_comp]
    have hImg := (MeasurableEmbedding.subtype_coe hV).measurableSet_image.mpr hS
    exact hImg.image_of_continuousOn_injOn (hq.mono (Subtype.coe_image_subset V S))
      (hInj.mono (Subtype.coe_image_subset V S))
  let E := Equiv.ofBijective p ⟨hIn,hOn⟩
  let i (y : Y) := (E.symm y).val
  have hEInv : Measurable E.symm := hEmb.measurable_comp_iff.mp (by
    rw [show p ∘ E.symm = id from funext E.apply_symm_apply]
    exact measurable_id)
  have hi : Measurable i := measurable_subtype_coe.comp hEInv
  have hL : i ∘ q =ᵐ[μ.restrict V] id := by
    filter_upwards [ae_restrict_mem hV] with x hx
    exact congrArg Subtype.val (E.symm_apply_apply ⟨x,hx⟩)
  have hI : MeasurePreserving i ν (μ.restrict V) := by
    refine ⟨hi,?_⟩
    rw [← hM.map_eq,Measure.map_map hi hM.measurable,Measure.map_congr hL,Measure.map_id]
  let U : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (μ.restrict V) := Lp.compMeasurePreservingₗᵢ ℂ q hM
  refine ⟨U,?_,fun f => Lp.coeFn_compMeasurePreserving f hM⟩
  intro y
  let x := Lp.compMeasurePreserving i hI y
  refine ⟨x,?_⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving x hM,
    hM.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving y hI),hL] with z hz hy hId
  change (U x : X → ℂ) z = y z
  calc
    _ = x (q z) := hz
    _ = y (i (q z)) := hy
    _ = _ := congrArg (fun t => y t) hId

end WP.V5.Spectral.SchulzeExact
