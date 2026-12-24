import Papers.WP.Proof.Geometry.MarkedParabolicPants.MovingKleinCoreInterior
import Papers.WP.Proof.Geometry.MarkedParabolicPants.SmoothMarkedMatrixAction

/-! Actual core-interior stability for the supplied family of physical
parabolic generators, with no core data assumed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover

theorem marked_pair_core_interior_eventually {I : Set ℝ} (hI : IsOpen I) {s₀ : ℝ} (hI₀ : s₀ ∈ I)
    {X Y : ℝ → SL(2,ℝ)} (hX : SmoothMatrixEntries I X) (hY : SmoothMatrixEntries I Y)
    {z : ℍ} (hz : z ∈ interior (coreDomain (pairEffectiveGroup (X s₀) (Y s₀)))) :
    ∀ᶠ p in 𝓝 (s₀,z), (p : ℝ × ℍ).2 ∈ interior (coreDomain (pairEffectiveGroup (X p.1) (Y p.1))) := by
  let Γ (s : ℝ) := pairEffectiveGroup (X s) (Y s)
  let q := QuotientGroup.mk' (Subgroup.center SL(2,ℝ))
  have hA (x : ℍ) (hx : x ∈ axialUnion (Γ s₀)) :
      ∃ f : ℝ → ℍ, ContinuousAt f s₀ ∧ f s₀ = x ∧
        ∀ᶠ s in 𝓝 s₀, f s ∈ axialUnion (Γ s) := by
    obtain ⟨δ,hδ⟩ := mem_iUnion.mp hx
    obtain ⟨hAx,hxAx⟩ := mem_iUnion.mp hδ
    obtain ⟨D,⟨g,hgD⟩,hD⟩ := δ.property
    let A (s : ℝ) := pairRepresentation (X s) (Y s) g
    have hProj : q (A s₀) = (δ : PSL2) :=
      (congrArg q hgD).trans hD
    have hCVal : ContinuousOn (fun s => (A s).val) I :=
      continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
        (pairRepresentation_smooth_entries hX hY g i j).continuousOn
    have hCA : ContinuousAt A s₀ :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
        (hCVal.continuousAt (hI.mem_nhds hI₀))
    have hAx' : IsAxial (QuotientGroup.mk (A s₀)) := by
      change IsAxial (q (A s₀))
      rwa [hProj]
    have hxAx' : x ∈ axisSet (QuotientGroup.mk (A s₀)) := by
      change x ∈ axisSet (q (A s₀))
      rwa [hProj]
    obtain ⟨f,hf,h0,hEnd⟩ := axial_point_continuous_local hCA hAx' x hxAx'
    refine ⟨f,hf,h0,hEnd.mono fun s hs => ?_⟩
    let δ' : Γ s := ⟨q (A s),⟨A s,⟨g,rfl⟩,rfl⟩⟩
    exact mem_iUnion.mpr ⟨δ',mem_iUnion.mpr ⟨hs.1,hs.2⟩⟩
  exact actual_core_interior_open_near_reference hA hz

#print axioms marked_pair_core_interior_eventually

end WP.V5.Stage1.MarkedPantsFamilyProposal
