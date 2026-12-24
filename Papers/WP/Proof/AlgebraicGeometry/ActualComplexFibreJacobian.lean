import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSlices

/-! Real two-dimensional fibre coordinates and the volume formula on a local inverse.
The patch weights need not be characteristic functions or have disjoint supports. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch

variable {d e : ℕ}

def coordinates (h : e = d + 1) : RealModel d × RealModel 1 → RealModel e :=
  let a : Fin (2 * d) ⊕ Fin (2 * 1) ≃ Fin (2 * e) :=
    finSumFinEquiv.trans (finCongr (by omega))
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * e) => ℝ) a) ∘
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (2 * d) ⊕ Fin (2 * 1) => ℝ)).symm

theorem coordinates_preserving (h : e = d + 1) : MeasurePreserving (coordinates h) := by
  let a : Fin (2 * d) ⊕ Fin (2 * 1) ≃ Fin (2 * e) :=
    finSumFinEquiv.trans (finCongr (by omega))
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin (2 * e) => ℝ) a).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin (2 * d) ⊕ Fin (2 * 1) => ℝ))

theorem map_density {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (hf : Measurable f)
    (hm : μ.map f = ν) {r : B → ℝ≥0∞} (hr : Measurable r) :
    (μ.withDensity (r ∘ f)).map f = ν.withDensity r := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs]
  exact (show MeasurePreserving f μ ν from ⟨hf,hm⟩).setLIntegral_comp_preimage hs hr

structure Patch (e : ℕ) where
  dom : Set (RealModel e)
  fn : RealModel e → RealModel e
  deriv : RealModel e → RealModel e →L[ℝ] RealModel e
  share : RealModel e → ℝ≥0
  measurable_dom : MeasurableSet dom
  measurable_fn : Measurable fn
  measurable_det : Measurable (fun x => |(deriv x).det|)
  measurable_share : Measurable share
  differentiable : ∀ x ∈ dom, HasFDerivWithinAt fn (deriv x) dom x
  injective : Set.InjOn fn dom
  supported : Function.support share ⊆ fn '' dom

namespace Patch

variable (P : Patch e)

def jac (x : RealModel e) : ℝ≥0 := P.dom.indicator (fun y => |(P.deriv y).det|.toNNReal) x

theorem jac_measurable : Measurable P.jac :=
  P.measurable_det.real_toNNReal.indicator P.measurable_dom

theorem jac_volume :
    ((volume : Measure (RealModel e)).withDensity (fun x => ↑(P.jac x))).map P.fn =
      volume.restrict (P.fn '' P.dom) := by
  have he : (fun x => (P.jac x : ℝ≥0∞)) =
      P.dom.indicator (fun x => ENNReal.ofReal |(P.deriv x).det|) := by
    ext x
    by_cases hx : x ∈ P.dom <;> simp [jac, hx, ENNReal.ofReal]
  rw [he, withDensity_indicator P.measurable_dom]
  exact map_withDensity_abs_det_fderiv_eq_addHaar volume P.measurable_dom.nullMeasurableSet
    P.differentiable P.injective

def weight (x : RealModel e) : ℝ≥0 := P.jac x * P.share (P.fn x)

theorem weight_measurable : Measurable P.weight :=
  P.jac_measurable.mul (P.measurable_share.comp P.measurable_fn)

theorem weight_volume :
    ((volume : Measure (RealModel e)).withDensity (fun x => ↑(P.weight x))).map P.fn =
      volume.withDensity (fun x => ↑(P.share x)) := by
  let r := fun x => (P.share x : ℝ≥0∞)
  have hr : Measurable r := P.measurable_share.coe_nnreal_ennreal
  have hp : MeasurableSet (P.fn '' P.dom) :=
    P.measurable_dom.image_of_measurable_injOn P.measurable_fn P.injective
  have he : (fun x => (P.weight x : ℝ≥0∞)) =
      (fun x => (P.jac x : ℝ≥0∞)) * (r ∘ P.fn) := by
    funext x
    exact ENNReal.coe_mul _ _
  have hw : (P.fn '' P.dom).indicator r = r := by
    funext x
    by_cases hx : x ∈ P.fn '' P.dom
    · exact Set.indicator_of_mem hx r
    have h : P.share x = 0 := by
      by_contra hn
      exact hx (P.supported hn)
    simp [r, hx, h]
  rw [he, withDensity_mul volume P.jac_measurable.coe_nnreal_ennreal
    (hr.comp P.measurable_fn), map_density P.measurable_fn P.jac_volume hr,
    ← withDensity_indicator hp, hw]

end Patch

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
