import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ExteriorQuotientDescent
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualLiftedLineExterior

/-! Homeomorphic descent of the actual cyclic exterior carrier, including
its noncompact branch and its original physical boundary points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

/-- The actual compact or noncompact carrier descends with the original
cyclic identifications. The only separate boundary premise identifies
fibers of the literal attaching line, where the complement stabilizer
comparison does not apply directly. -/
theorem actual_periodic_exterior_carrier_descends
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hCInv : Invariant Γ C)
    (K : Set (OrbitSurface Γ)) (hK : IsClosed K) (z : ℍ)
    (hz : z ∈ (OrbitSurface.projection Γ ⁻¹' K)ᶜ) (γ : Γ)
    (V : Set ℍ) (hV : V = connectedComponentIn (OrbitSurface.projection Γ ⁻¹' K)ᶜ z)
    (hOpen : IsOpen V) (hStab : MulAction.stabilizer Γ V = Subgroup.zpowers γ)
    (L : Set ℍ) (hL : closure V \ V = L) (hLFront : L ⊆ frontier (OrbitSurface.projection Γ ⁻¹' K))
    (hNear : ∀ a ∈ L, ∃ O : Set ℍ, IsOpen O ∧ a ∈ O ∧ O \ (OrbitSurface.projection Γ ⁻¹' K) ⊆ V)
    (hFib : ∀ a ∈ L, ∀ b ∈ L, OrbitSurface.projection Γ a = OrbitSurface.projection Γ b →
      OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) a =
        OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) b) :
    let H := Subgroup.zpowers (γ : SL(2, ℝ))
    let hH : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
    let S := closure V ∩ C
    ∃ e : (OrbitSurface.projection H '' S) ≃ₜ (OrbitSurface.projection Γ '' S),
      ∀ a, (e a).val = SubgroupLoops.inclusion H Γ hH a.val := by
  dsimp only
  let H := Subgroup.zpowers (γ : SL(2, ℝ))
  let hH : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hH
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hH
  let π := OrbitSurface.projection Γ
  let q := OrbitSurface.projection H
  let p := SubgroupLoops.inclusion H Γ hH
  let W := π ⁻¹' K
  let S := closure V ∩ C
  have hW : IsClosed W := hK.preimage (OrbitSurface.continuous_projection Γ)
  have hVSub : V ⊆ Wᶜ := hV.symm ▸ connectedComponentIn_subset _ _
  have hLW : L ⊆ W := hLFront.trans hW.frontier_subset
  have hFinv (g : Γ) : g • W = W := by
    apply le_antisymm
    · rintro _ ⟨a,ha,rfl⟩
      change OrbitSurface.projection Γ (g • a) ∈ K
      rwa [OrbitSurface.projection_smul]
    · intro a ha
      refine ⟨g⁻¹ • a,?_,smul_inv_smul g a⟩
      change OrbitSurface.projection Γ (g⁻¹ • a) ∈ K
      rwa [OrbitSurface.projection_smul]
  have hTransfer {a b : ℍ} (ha : a ∈ V) (hb : b ∈ V) (he : π a = π b) : q a = q b := by
    obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff Γ a b).mp he
    let E : ℍ ≃ₜ ℍ := Homeomorph.smul (d : SL(2, ℝ))
    have hE : E '' V = connectedComponentIn Wᶜ (E z) := by
      rw [hV,E.image_connectedComponentIn hz,E.image_compl,show E '' W=W from hFinv d]
    have hbE : b ∈ E '' V := ⟨a,ha,hd⟩
    have hdV : d ∈ MulAction.stabilizer Γ V := by
      change E '' V = V
      exact hE.trans ((connectedComponentIn_eq (hE ▸ hbE)).trans
        ((connectedComponentIn_eq (hV ▸ hb)).symm.trans hV.symm))
    have hdH : (d : SL(2, ℝ)) ∈ H := Subgroup.mem_zpowers_iff.mpr (by
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hStab ▸ hdV)
      exact ⟨n,congrArg Subtype.val hn⟩)
    exact (OrbitSurface.projection_eq_iff H a b).mpr ⟨⟨d.val,hdH⟩,hd⟩
  have hPiW {a b : ℍ} (he : π a = π b) : a ∈ W ↔ b ∈ W := by
    change π a ∈ K ↔ π b ∈ K
    rw [he]
  have hInj : InjOn p (q '' S) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ he
    have he' : π a = π b := (SubgroupLoops.inclusion_projection H Γ hH a).symm.trans
      (he.trans (SubgroupLoops.inclusion_projection H Γ hH b))
    by_cases haV : a ∈ V
    · have hbV : b ∈ V := by
        by_contra hn
        have hbL : b ∈ L := hL ▸ ⟨hb.1,hn⟩
        exact (hVSub haV) ((hPiW he').mpr (hLW hbL))
      exact hTransfer haV hbV he'
    · have haL : a ∈ L := hL ▸ ⟨ha.1,haV⟩
      have hbV : b ∉ V := fun h => (hVSub h) ((hPiW he').mp (hLW haL))
      exact hFib a haL b (hL ▸ ⟨hb.1,hbV⟩) he'
  have hFront : frontier W = π ⁻¹' frontier K := by
    exact ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.preimage_frontier_eq_frontier_preimage
      (OrbitSurface.continuous_projection Γ) K).symm
  have hCPre : π ⁻¹' π '' C = C := preimage_imageDomain Γ C hCInv
  have hLocal : ∀ a ∈ S, ∃ O : Set ℍ, IsOpen O ∧ a ∈ O ∧ O ∩ π ⁻¹' (π '' S) ⊆ S := by
    intro a ha
    have hCFrom {b : ℍ} (hb : b ∈ π ⁻¹' (π '' S)) : b ∈ C :=
      hCPre ▸ (preimage_mono (image_mono (show S ⊆ C from inter_subset_right)) hb)
    by_cases h : a ∈ V
    · exact ⟨V,hOpen,h,fun _ hb => ⟨subset_closure hb.1,hCFrom hb.2⟩⟩
    · have haL : a ∈ L := hL ▸ ⟨ha.1,h⟩
      obtain ⟨O,hO,haO,hOV⟩ := hNear a haL
      refine ⟨O,hO,haO,?_⟩
      intro b hb
      refine ⟨?_,hCFrom hb.2⟩
      by_cases hbW : b ∈ W
      · obtain ⟨d,hd,he⟩ := hb.2
        have hdW : d ∈ W := (hPiW he).mpr hbW
        have hdL : d ∈ L := hL ▸ ⟨hd.1,fun hV' => (hVSub hV') hdW⟩
        have hDb : b ∈ frontier W := by
          have hdF := hLFront hdL
          rw [hFront] at hdF ⊢
          change π b ∈ frontier K
          rw [←show π d = π b from he]
          exact hdF
        apply mem_closure_iff.mpr
        intro U hU hbU
        have hCl : b ∈ closure Wᶜ := by
          rw [closure_compl]
          exact hDb.2
        obtain ⟨c,hc,hcW⟩ := mem_closure_iff.mp hCl (U ∩ O) (hU.inter hO) ⟨hbU,hb.1⟩
        exact ⟨c,hc.1,hOV ⟨hc.2,hcW⟩⟩
      · exact subset_closure (hOV ⟨hb.1,hbW⟩)
  exact homeomorph_projection_images_of_locally_saturated q π p
    (OrbitSurface.continuous_projection H) (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
    p.continuous (SubgroupLoops.inclusion_projection H Γ hH)
    S hInj hLocal

open WP.External.ShortLoopStraighteningGeometry WP.Topology.PeriodicPathLift
open WP.Geometry.HyperbolicModel.FreeLoops

/-- Equality in the original quotient between two points on this same
complete periodic line is already equality in its actual cyclic quotient.
The proof keeps the original once-around simple parametrization. -/
theorem actual_periodic_frontier_fibres_are_cyclic
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (F : C(unitInterval, ℍ))
    (γ : Γ) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t) :
    let L := range (wholeLift Γ F γ hEnd)
    ∀ a ∈ L, ∀ b ∈ L, OrbitSurface.projection Γ a = OrbitSurface.projection Γ b →
      OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) a =
        OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) b := by
  dsimp only
  let H := Subgroup.zpowers (γ : SL(2, ℝ))
  let q := OrbitSurface.projection H
  let π := OrbitSurface.projection Γ
  let T := deckHomeomorph Γ γ
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ he
  have hFrac (x : ℝ) : π (wholeLift Γ F γ hEnd x) = f.map (fractionParameter x) :=
    (periodicExtension_projection T F hEnd π (OrbitSurface.projection_smul Γ γ) x).trans (hF _)
  have hST : fractionParameter s = fractionParameter t := hf (fractionParameter_mem_Ico s)
    (fractionParameter_mem_Ico t) ((hFrac s).symm.trans (he.trans (hFrac t)))
  have hCyc (x : ℝ) : q (wholeLift Γ F γ hEnd x) = q (F (fractionParameter x)) :=
    periodicExtension_projection T F hEnd q
      (OrbitSurface.projection_smul H ⟨γ,Subgroup.mem_zpowers _⟩) x
  exact (hCyc s).trans ((congrArg (q ∘ F) hST).trans (hCyc t).symm)

end WP.V5.Stage1.SupportRelativeCandidate
