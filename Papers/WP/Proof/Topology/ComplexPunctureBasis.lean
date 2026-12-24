import Papers.WP.Proof.Topology.FinitePunctureCompactification
import Papers.WP.Proof.Topology.PlanarMarkedPointMotion
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! Complex disc charts provide connected deleted neighborhoods of
the exact finite marked points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Filter Function Topology

namespace WP.Topology

/-- A local complex coordinate at each marked point supplies the true
punctured neighborhood basis needed for finite compactification. -/
theorem connectedPunctureBasis_of_complex_charts
    {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X} (hAf : A.Finite)
    (charts : ∀ a ∈ A, ∃ e : OpenPartialHomeomorph X ℂ, a ∈ e.source) :
    ConnectedPunctureBasis A := by
  intro a ha U hU
  obtain ⟨e,hea⟩ := charts a ha
  obtain ⟨O,hOU,hO,haO⟩ := mem_nhds_iff.mp hU
  let W := e.source ∩ O ∩ (A \ {a})ᶜ
  have hW : IsOpen W := (e.open_source.inter hO).inter
    (hAf.sdiff (t := {a})).isClosed.isOpen_compl
  have haW : a ∈ W := ⟨⟨hea,haO⟩,fun h => h.2 rfl⟩
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (e.image_mem_nhds hea (hW.mem_nhds haW))
  let B := ball (e a) ε
  let V := e.source ∩ e ⁻¹' B
  have hV : IsOpen V := e.isOpen_inter_preimage isOpen_ball
  have haV : a ∈ V := ⟨hea,mem_ball_self hε⟩
  have hTarget : B ⊆ e.target := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := hBall hz
    exact e.map_source hx.1.1
  have hVW : V ⊆ W := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hBall hx.2
    exact e.injOn hy.1.1 hx.1 he ▸ hy
  have hOnly (x : X) (hx : x ∈ V) (hA : x ∈ A) : x = a := by
    by_contra hn
    exact (hVW hx).2 ⟨hA,hn⟩
  have hWitness : e.symm '' (B \ {e a}) = V \ A := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hs := hTarget hz.1
      have hImage : e.symm z ∈ V := ⟨e.map_target hs,by
        change e (e.symm z) ∈ B
        rw [e.right_inv hs]
        exact hz.1⟩
      refine ⟨hImage,fun hA => hz.2 ?_⟩
      rw [←e.right_inv hs]
      exact congrArg e (hOnly _ hImage hA)
    · intro hx
      refine ⟨e x,⟨hx.1.2,fun he => hx.2 ((e.injOn hx.1.1 hea he).symm ▸ ha)⟩,
        e.left_inv hx.1.1⟩
  have hConn : IsConnected (B \ {e a}) := by
    refine ⟨?_,PlanarMarkedPointMotion.isPreconnected_ball_diff_singleton _ _ hε⟩
    obtain ⟨z,hz,hz'⟩ := (dense_compl_singleton (e a)).inter_open_nonempty B isOpen_ball
      ⟨e a,mem_ball_self hε⟩
    exact ⟨z,hz,hz'⟩
  refine ⟨V,hV,haV,fun x hx => hOU (hVW hx).1.2,fun x hx => hOnly x hx.1 hx.2,?_⟩
  rw [←hWitness]
  exact hConn.image _ (e.symm.continuousOn.mono (sdiff_subset.trans hTarget))

#print axioms connectedPunctureBasis_of_complex_charts

end WP.Topology
