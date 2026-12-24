import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNCuspLimit

/-! Local estimates need only concern the Hermitian forms on smooth curves. -/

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


namespace SmoothCurves.Metrics

variable {hr} (M : Metrics hr) (L : Fin n → ℝ) (H : Height hr)

/-- Absolute control in a frame of the same volume as bounded auxiliary coordinates.
This does not require the limiting WP metric to be complete. -/
def Cusp (i : Idx) (p : V) : Prop :=
  ∃ U : Set V, IsOpen U ∧ p ∈ U ∧ ∃ f : V → V,
    let S := U ∩ smoothOpen hr i
    InjOn f S ∧ Bornology.IsBounded (f '' S) ∧ DifferentiableOn ℝ f S ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, ∃ A : V →L[ℝ] V,
        |A.det| * |(fderiv ℝ f x).det| = 1 ∧ ‖A‖ ≤ B ∧
        ‖(M.curvature L i x).compContinuousLinearMap A‖ ≤ B ∧
        ‖(fderiv ℝ (H.value i) x).comp A‖ ≤ B ∧
        ‖((M.connections.potential L).form i x).compContinuousLinearMap A‖ ≤ B

private theorem pull_bound {r : ℕ} {θ : Alt d₀ r} {B C : ℝ} {A : V →L[ℝ] V}
    (ha : ‖A‖ ≤ B) (hθ : ‖θ‖ ≤ C) : ‖θ.compContinuousLinearMap A‖ ≤ C * B ^ r := by
  apply (θ.norm_compContinuousLinearMap_le A).trans
  rw [Fintype.card_fin]
  exact mul_le_mul hθ (pow_le_pow_left₀ (norm_nonneg _) ha _) (by positivity)
    ((norm_nonneg θ).trans hθ)

theorem bounded (i : Idx) {p : V} (hp : p ∈ (charts hr).C.chart i)
    (h : M.Cusp L H i p) : (M.gauge L H).BoundedCoordinates L i p := by
  obtain ⟨U,ho,hu,f,hf,hb,hd,B,hB,h⟩ := h
  let v := (reference hr L).localForm i
  let w := (smoothSlice hr L).val.val i
  let c := ‖v p‖ + 1
  let d := ‖w p‖ + 1
  have hc : 0 ≤ c := by unfold c; positivity
  have hw : 0 ≤ d := by unfold d; positivity
  have hh : ContinuousAt v p := ((reference hr L).smooth i).continuousOn.continuousAt
    (((charts hr).C.chartOpen i).mem_nhds hp)
  have he : ContinuousAt w p := ((charts hr).C.smoothAt (smoothSlice hr L).val i hp).continuousAt
  let W := U ∩ {z | ‖v z‖ < c ∧ ‖w z‖ < d}
  have hp' : p ∈ interior W := by
      rw [mem_interior_iff_mem_nhds]
      exact inter_mem (ho.mem_nhds hu) ((hh.norm.eventually
        (gt_mem_nhds (lt_add_one _))).and (he.norm.eventually (gt_mem_nhds (lt_add_one _))))
  have hs : interior W ∩ smoothOpen hr i ⊆ U ∩ smoothOpen hr i :=
    fun _ hx => ⟨(interior_subset hx.1).1,hx.2⟩
  let T := d * B ^ 2 + (B + d * B ^ 2) + B * (B + c * B ^ 1)
  refine ⟨interior W,isOpen_interior,hp',f,hf.mono hs,hb.subset (image_mono hs),
    hd.mono hs,T,by unfold T; positivity,?_⟩
  intro x hx
  obtain ⟨A,hA,ha,h₂,h₃,h₄⟩ := h x (hs hx)
  obtain ⟨hc',hd'⟩ := (show x ∈ W from interior_subset hx.1).2
  have hv := pull_bound ha hc'.le
  have hw' := pull_bound ha hd'.le
  refine ⟨A,hA,hw'.trans ?_,?_,?_⟩
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  · change ‖(extDeriv ((M.connections.potential L).difference i) x).compContinuousLinearMap A‖ ≤ _
    rw [Potential.derivative _ i hx.2,M.connections.derivative L i hx.2]
    let D := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 2) (F := ℝ) A
    change ‖D (M.curvature L i x - w x)‖ ≤ _
    rw [map_sub]
    exact (norm_sub_le _ _).trans <| (add_le_add h₂ hw').trans
      (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity))
  let D := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 1) (F := ℝ) A
  change ‖(fderiv ℝ (H.value i) x).comp A‖ *
    ‖D ((M.connections.potential L).form i x - v x)‖ ≤ _
  rw [map_sub]
  exact (mul_le_mul h₃ ((norm_sub_le _ _).trans (add_le_add h₄ hv)) (norm_nonneg _) hB).trans
    (le_add_of_nonneg_left (by positivity))

end SmoothCurves.Metrics
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
