import Papers.WP.Proof.Geometry.ActualWeakGradient.RealLipschitz
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Compactness.Lindelof

/-! Weak derivatives and Rademacher on an open coordinate region for
locally Lipschitz functions. A single compact neighborhood of the
test support supplies each ordinary Lipschitz integration by parts. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped Topology

namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets

theorem weakGradientOn_of_locallyLipschitzOn {U : Set Plane} (hU : IsOpen U)
    {f : Plane → ℝ} (hf : LocallyLipschitzOn U f) :
    WeakGradientOn U (fun p => (f p:ℂ))
      (fun p => ((lineDeriv ℝ f p (1,0):ℝ):ℂ))
      (fun p => ((lineDeriv ℝ f p (0,1):ℝ):ℂ)) := by
  apply weakGradientOn_of_compact_neighborhood
  intro Q hQ hQU
  obtain ⟨K,hK,hQK,hKU⟩ := exists_compact_between hQ hU hQU
  obtain ⟨M,hM⟩ := (hf.mono hKU).exists_lipschitzOnWith_of_compact hK
  exact ⟨interior K,isOpen_interior,hQK,weakGradientOn_real_lipschitz isOpen_interior
    (hM.mono interior_subset)⟩

theorem ae_differentiableAt_of_locallyLipschitzOn_open {U : Set Plane} (hU : IsOpen U)
    {f : Plane → ℝ} (hf : LocallyLipschitzOn U f) :
    ∀ᵐ p ∂volume, p ∈ U → DifferentiableAt ℝ f p := by
  classical
  have hN (x : U) : ∃ (V : Set Plane) (D : NNReal), IsOpen V ∧ x.val ∈ V ∧
      LipschitzOnWith D f V := by
    obtain ⟨D,T,hT,hL⟩ := hf x.property
    rw [hU.nhdsWithin_eq x.property] at hT
    obtain ⟨V,hVT,hV,hx⟩ := mem_nhds_iff.mp hT
    exact ⟨V,D,hV,hx,hL.mono hVT⟩
  choose V D hV hx hL using hN
  obtain ⟨A,hA,hCov⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover V hV
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hx ⟨p,hp⟩⟩)
  let _ : Countable A := hA.to_subtype
  have hEach (i : A) : ∀ᵐ p ∂volume, p ∈ V i.val → DifferentiableAt ℝ f p := by
    filter_upwards [(hL i.val).ae_differentiableWithinAt_of_mem (μ:=(volume:Measure Plane))]
      with p h hp
    exact (h hp).differentiableAt ((hV i.val).mem_nhds hp)
  filter_upwards [ae_all_iff.mpr hEach] with p h hp
  obtain ⟨i,hi,hpi⟩ := mem_iUnion₂.mp (hCov hp)
  exact h ⟨i,hi⟩ hpi

end WP.V5.Stage1.FermiCollar
