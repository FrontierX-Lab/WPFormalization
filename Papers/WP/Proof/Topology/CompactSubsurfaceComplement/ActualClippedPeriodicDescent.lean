import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualPeriodicExteriorDescent
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualExteriorCoverage
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ClippedExteriorComponent

/-! The actual clipped periodic exterior descends homeomorphically on
its whole attachment and all retained physical boundary points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

/-- The closures of the literal clipped cyclic image and literal
clipped original orbit image descend through the exact subgroup map. -/
theorem actual_clipped_periodic_exterior_closure_descends
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hCInv : Invariant Γ C) (hClosed : IsClosed C)
    (K : Set (OrbitSurface Γ)) (hK : IsClosed K) (z : ℍ)
    (hz : z ∈ (OrbitSurface.projection Γ ⁻¹' K)ᶜ) (γ : Γ)
    (V : Set ℍ) (hV : V = connectedComponentIn (OrbitSurface.projection Γ ⁻¹' K)ᶜ z)
    (hOpen : IsOpen V) (hStab : MulAction.stabilizer Γ V = Subgroup.zpowers γ)
    (L : Set ℍ) (hL : closure V \ V = L) (hLIn : L ⊆ interior C)
    (hLFront : L ⊆ frontier (OrbitSurface.projection Γ ⁻¹' K))
    (hLocal : ∀ a ∈ frontier (OrbitSurface.projection Γ ⁻¹' K),
      ∃ b ∈ (OrbitSurface.projection Γ ⁻¹' K)ᶜ, ∃ O : Set ℍ, IsOpen O ∧ a ∈ O ∧
        O \ (OrbitSurface.projection Γ ⁻¹' K) ⊆
          connectedComponentIn (OrbitSurface.projection Γ ⁻¹' K)ᶜ b)
    (hFib : ∀ a ∈ L, ∀ b ∈ L, OrbitSurface.projection Γ a = OrbitSurface.projection Γ b →
      OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) a =
        OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) b) :
    let H := Subgroup.zpowers (γ : SL(2, ℝ))
    let hH : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
    let q := OrbitSurface.projection H
    let π := OrbitSurface.projection Γ
    ∃ e : closure (q '' (V ∩ C)) ≃ₜ closure (π '' (V ∩ C)),
      ∀ a, (e a).val = SubgroupLoops.inclusion H Γ hH a.val := by
  dsimp only
  let H := Subgroup.zpowers (γ : SL(2, ℝ))
  let hH : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hH
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hH
  let π := OrbitSurface.projection Γ
  let q := OrbitSurface.projection H
  let W := π ⁻¹' K
  have hNear : ∀ a ∈ L, ∃ O : Set ℍ, IsOpen O ∧ a ∈ O ∧ O \ W ⊆ V := by
    intro a ha
    have haD : a ∈ closure V \ V := hL.symm ▸ ha
    obtain ⟨b,hb,O,hO,haO,hOB⟩ := hLocal a (hLFront ha)
    obtain ⟨w,hwO,hwV⟩ := mem_closure_iff.mp haD.1 O hO haO
    have hwB := hOB ⟨hwO,(hV ▸ connectedComponentIn_subset Wᶜ z) hwV⟩
    have hEq : connectedComponentIn Wᶜ b = V :=
      (connectedComponentIn_eq hwB).trans ((connectedComponentIn_eq (hV ▸ hwV)).symm.trans hV.symm)
    exact ⟨O,hO,haO,hEq ▸ hOB⟩
  obtain ⟨E,hE⟩ := actual_periodic_exterior_carrier_descends Γ C hCInv K hK z hz γ V hV
    hOpen hStab L hL hLFront hNear hFib
  have hVInv : Invariant H V := by
    intro g a ha
    let δ : Γ := ⟨g.val,hH g.property⟩
    have hδ : δ ∈ Subgroup.zpowers γ := by
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
      exact Subgroup.mem_zpowers_iff.mpr ⟨n,Subtype.ext hn⟩
    have hδV : δ ∈ MulAction.stabilizer Γ V := hStab.symm ▸ hδ
    exact (MulAction.mem_stabilizer_iff.mp hδV) ▸ (show g • a ∈ δ • V from ⟨a,ha,rfl⟩)
  have hInvClipped : Invariant H (V ∩ C) := fun g a ha =>
    ⟨hVInv g a ha.1,hCInv ⟨g.val,hH g.property⟩ a ha.2⟩
  have hClInv : Invariant H (closure (V ∩ C)) := by
    intro g a ha
    let M : ℍ ≃ₜ ℍ := Homeomorph.smul (g : SL(2, ℝ))
    have hM : M '' (V ∩ C) ⊆ V ∩ C := by rintro _ ⟨b,hb,rfl⟩; exact hInvClipped g b hb
    have hCl : M '' closure (V ∩ C) ⊆ closure (V ∩ C) := by rw [M.image_closure]; exact closure_mono hM
    exact hCl (mem_image_of_mem M ha)
  have hCl : closure (V ∩ C) = closure V ∩ C :=
    closure_inter_of_attachment_subset_interior V C hClosed (hL.symm ▸ hLIn)
  have hqCl : closure (q '' (V ∩ C)) = q '' (closure V ∩ C) := by
    rw [←hCl]
    have hq := OrbitSurface.isOpenQuotientMap_projection H
    apply hq.surjective.preimage_injective
    rw [hq.isOpenMap.preimage_closure_eq_closure_preimage hq.continuous]
    rw [show q ⁻¹' q '' (V ∩ C) = V ∩ C from preimage_imageDomain H _ hInvClipped,
      show q ⁻¹' q '' closure (V ∩ C) = closure (V ∩ C) from preimage_imageDomain H _ hClInv]
  have hπCl : closure (π '' V) = π '' closure V := hV.symm ▸
    actual_ambient_exterior_closure_image_eq Γ K hK z hz hLocal
  have hπC := OrbitSurface.isOpenQuotientMap_projection Γ
  have hπSat : π ⁻¹' π '' C = C := preimage_imageDomain Γ C hCInv
  have hPiInter (S : Set ℍ) : π '' S ∩ π '' C = π '' (S ∩ C) := by
    apply le_antisymm _ (image_inter_subset _ _ _)
    rintro a ⟨⟨x,hx,rfl⟩,ha⟩
    exact ⟨x,⟨hx,hπSat ▸ (show x ∈ π ⁻¹' π '' C from ha)⟩,rfl⟩
  have hπAttach : closure (π '' V) \ π '' V ⊆ interior (π '' C) := by
    rintro a ⟨ha,hn⟩
    have ha' : a ∈ π '' closure V := hπCl ▸ ha
    obtain ⟨x,hx,rfl⟩ := ha'
    have hxL : x ∈ L := hL ▸ ⟨hx,fun he => hn (mem_image_of_mem π he)⟩
    exact interior_maximal (image_mono interior_subset) (hπC.isOpenMap _ isOpen_interior)
      (mem_image_of_mem π (hLIn hxL))
  have hπClipped : closure (π '' (V ∩ C)) = π '' (closure V ∩ C) := by
    rw [←hPiInter V,closure_inter_of_attachment_subset_interior (π '' V) (π '' C)
      (imageDomain_closed Γ C hCInv hClosed) hπAttach,hπCl,hPiInter]
  refine ⟨(Homeomorph.setCongr hqCl).trans (E.trans (Homeomorph.setCongr hπClipped.symm)),?_⟩
  intro a
  exact hE ((Homeomorph.setCongr hqCl) a)

end WP.V5.Stage1.SupportRelativeCandidate
