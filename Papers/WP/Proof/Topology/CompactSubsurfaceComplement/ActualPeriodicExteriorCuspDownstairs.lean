import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualCyclicExteriorCusp
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualPeriodicExteriorDescent
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualExteriorCoverage

/-! The original genuine quotient keeps the exact closed half-cylinder
of a chosen essential exterior with no physical boundary contact. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.FreeLoops

/-- A noncompact periodic exterior contained in the original domain
projects to its complete actual closed relative cusp model. -/
theorem actual_periodic_relativeCusp_downstairs
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hCInv : Invariant Γ C)
    (K : Set (OrbitSurface Γ)) (hK : IsClosed K) (z : ℍ)
    (hz : z ∈ (OrbitSurface.projection Γ ⁻¹' K)ᶜ)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (F : C(unitInterval, ℍ))
    (γ : Γ) (hγ : γ ≠ 1) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (V : Set ℍ) (hV : V = connectedComponentIn (OrbitSurface.projection Γ ⁻¹' K)ᶜ z)
    (hOpen : IsOpen V) (hStab : MulAction.stabilizer Γ V = Subgroup.zpowers γ)
    (hIn : closure V ⊆ C)
    (hAttach : closure V \ V = range (wholeLift Γ F γ hEnd))
    (hLFront : range (wholeLift Γ F γ hEnd) ⊆ frontier (OrbitSurface.projection Γ ⁻¹' K))
    (hLocal : ∀ a ∈ frontier (OrbitSurface.projection Γ ⁻¹' K),
      ∃ b ∈ (OrbitSurface.projection Γ ⁻¹' K)ᶜ, ∃ U : Set ℍ, IsOpen U ∧ a ∈ U ∧
        U \ (OrbitSurface.projection Γ ⁻¹' K) ⊆
          connectedComponentIn (OrbitSurface.projection Γ ⁻¹' K)ᶜ b) :
    RelativeCusp (OrbitSurface.projection Γ '' V)
      (OrbitSurface.projection Γ '' range (wholeLift Γ F γ hEnd)) := by
  let H := Subgroup.zpowers (γ : SL(2, ℝ))
  let hH : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hH
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hH
  let q := OrbitSurface.projection H
  let π := OrbitSurface.projection Γ
  let p := SubgroupLoops.inclusion H Γ hH
  let L := range (wholeLift Γ F γ hEnd)
  have hC : IsConnected V := hV.symm ▸ isConnected_connectedComponentIn_iff.mpr hz
  have hVH : Invariant H V := by
    intro g a ha
    let δ : Γ := ⟨g.val,hH g.property⟩
    have hδ : δ ∈ Subgroup.zpowers γ := by
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
      exact Subgroup.mem_zpowers_iff.mpr ⟨n,Subtype.ext hn⟩
    have hδV : δ ∈ MulAction.stabilizer Γ V := hStab.symm ▸ hδ
    exact (MulAction.mem_stabilizer_iff.mp hδV) ▸ (show g • a ∈ δ • V from ⟨a,ha,rfl⟩)
  have hCy := actual_cyclic_projected_whole_exterior_is_relativeCusp Γ f hf F γ hγ hEnd
    hF V hOpen hC hVH hAttach
  have hNear : ∀ a ∈ L, ∃ O : Set ℍ, IsOpen O ∧ a ∈ O ∧ O \ (π ⁻¹' K) ⊆ V := by
    intro a ha
    have haD : a ∈ closure V \ V := hAttach.symm ▸ (show a ∈ range (wholeLift Γ F γ hEnd) from ha)
    have hA : a ∈ closure V := haD.1
    obtain ⟨b,hb,O,hO,haO,hOB⟩ := hLocal a (hLFront ha)
    obtain ⟨w,hwO,hwV⟩ := mem_closure_iff.mp hA O hO haO
    have hwB := hOB ⟨hwO,(hV ▸ connectedComponentIn_subset (π ⁻¹' K)ᶜ z) hwV⟩
    have hEq : connectedComponentIn (π ⁻¹' K)ᶜ b = V :=
      (connectedComponentIn_eq hwB).trans ((connectedComponentIn_eq (hV ▸ hwV)).symm.trans hV.symm)
    exact ⟨O,hO,haO,hEq ▸ hOB⟩
  obtain ⟨E,hE⟩ := actual_periodic_exterior_carrier_descends Γ C hCInv K hK z hz γ V hV
    hOpen hStab L hAttach hLFront hNear (actual_periodic_frontier_fibres_are_cyclic Γ f hf F γ hEnd hF)
  have hS : closure V ∩ C = closure V := inter_eq_left.mpr hIn
  have hπCl : closure (π '' V) = π '' closure V := hV.symm ▸
    actual_ambient_exterior_closure_image_eq Γ K hK z hz hLocal
  have hqCl : closure (q '' V) = q '' closure V := by
    have hq := OrbitSurface.isOpenQuotientMap_projection H
    have hClInv : Invariant H (closure V) := by
      intro g a ha
      let M : ℍ ≃ₜ ℍ := Homeomorph.smul (g : SL(2, ℝ))
      have hM : M '' V ⊆ V := by rintro _ ⟨b,hb,rfl⟩; exact hVH g b hb
      have hCl : M '' closure V ⊆ closure V := by rw [M.image_closure]; exact closure_mono hM
      exact hCl (mem_image_of_mem M ha)
    apply hq.surjective.preimage_injective
    rw [hq.isOpenMap.preimage_closure_eq_closure_preimage hq.continuous]
    rw [show q ⁻¹' q '' V = V from preimage_imageDomain H V hVH,
      show q ⁻¹' q '' closure V = closure V from preimage_imageDomain H _ hClInv]
  have hQ : closure (q '' V) = q '' (closure V ∩ C) := by rw [hS]; exact hqCl
  have hP : π '' (closure V ∩ C) = closure (π '' V) := by rw [hS]; exact hπCl.symm
  obtain ⟨A,hA,hB⟩ := hCy
  let B := A.trans ((Homeomorph.setCongr hQ).trans (E.trans (Homeomorph.setCongr hP)))
  have hAt (a : LoopCircle × Ici (0 : ℝ)) : (B a).val = p (A a).val := hE _
  have hpQ (T : Set ℍ) : p '' (q '' T) = π '' T := by
    rw [image_image]
    rfl
  refine ⟨B,?_,?_⟩
  · change (fun a => (B a).val) '' _ = _
    rw [show (fun a => (B a).val) = p ∘ (fun a => (A a).val) from funext hAt,image_comp,hA,hpQ]
  · change range (fun s => (B (s,⟨0,by simp⟩)).val) = _
    rw [show (fun s => (B (s,⟨0,by simp⟩)).val) = p ∘ (fun s => (A (s,⟨0,by simp⟩)).val) from
      funext (fun s => hAt (s,⟨0,by simp⟩)),range_comp,hB,hpQ]

end WP.V5.Stage1.SupportRelativeCandidate
