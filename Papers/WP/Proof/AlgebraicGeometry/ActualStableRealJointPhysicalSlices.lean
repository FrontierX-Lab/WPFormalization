import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGermRealization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometry
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWeilPeterssonModuliFamily

/-! Passing from physical quotient measures to the total measurable family on stable slices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open WP.External MeasureTheory WP.V5.GenuineChildCut

theorem ChartApproximation.map {Q T : Type} [MeasurableSpace Q] [MeasurableSpace T]
    {ν : Measure Q} {L : Fin n → ℝ} (h : ChartApproximation hr ν L) (f : Q → T)
    (hf : Measurable f) : ChartApproximation hr (ν.map f) L := by
  obtain ⟨M,W,w,c,Ω,s,π,v,hp,hv,hn,hm,he⟩ := h
  refine ⟨M,W,w,c,Ω,s,fun k => f ∘ π k,v,fun k => hf.comp (hp k),hv,hn,?_,he⟩
  ext U hU
  rw [hm,Measure.map_apply hf hU,Measure.finsetSum_apply,Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.map_apply (hp k) (hf hU),Measure.map_apply (hf.comp (hp k)) hU]
  rfl

def PhysicalApproximation : Prop :=
  ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i),
    ChartApproximation hs (actualWPStableMeasure g n hs L hL) L

theorem PhysicalApproximation.total (h : PhysicalApproximation)
    (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i) :
    ChartApproximation hs (actualWPModuliMeasure g n L) L := by
  let e := actualWPStableModuliEquiv g n L hs hL
  have ht := ChartApproximation.map hs (h g n L hs hL) e.symm e.symm.measurable
  rw [← map_actualWPStableModuliEquiv g n L hs hL,Measure.map_map e.symm.measurable
    e.measurable,show e.symm ∘ ⇑e = id from funext e.symm_apply_apply,Measure.map_id] at ht
  exact ht

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
