import Papers.WP.Proof.Local.GenuineCutModuli.NativeCompletedOrientedReference
import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberFunnelExtension

/-! Two actual same-type native closed chambers have an oriented
comparison with their prescribed physical and cusp labels. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Filter Metric Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology unitInterval

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Topology PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hΓ : OrbitSurface.area Γ univ ≠ ⊤) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut)
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd' : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)

local notation "K₀" => deepParabolicTruncation Γ d
local notation "M₀" => coreBoundary Γ d
local notation "S" => actualClosedCuspCylinders Γ d hd (hdF.trans_le fillCut_small)
local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "K" => finiteCutCompactCore Δ F z hz
local notation "M" => markedCoreBoundary Δ F hs hd' z hz hf
local notation "J" => markedIndex Δ F z
local notation "A" => actualTargetCompactSet Δ F z hz
local notation "T" => actualTargetClosedCylinderEnds Δ F hs hd' z hz
local notation "U" => range (Sum.inr : ParabolicCuspClass D → J)
local notation "π" => OrbitSurface.projection Γ
local notation "ρ" => OrbitSurface.projection D

private theorem image_reference_selected_body
    (ε : ParabolicCuspClass Γ ≃ J) (H : OrbitSurface Γ ≃ₜ OrbitSurface D)
    (hCore : H '' K₀ = A) (hEnd : ∀ c, H '' (S).ends c = (T).ends (ε c)) :
    H '' (K₀ ∪ ⋃ c ∈ ε ⁻¹' U, (S).ends c) = imageDomain D C := by
  have hUnion : H '' (⋃ c ∈ ε ⁻¹' U, (S).ends c) = ⋃ i ∈ U, (T).ends i := by
    simp only [image_iUnion,hEnd]
    ext x
    simp only [mem_iUnion,mem_preimage]
    constructor
    · rintro ⟨i,hi,hx⟩
      exact ⟨ε i,hi,hx⟩
    · rintro ⟨i,hi,hx⟩
      refine ⟨ε.symm i,?_,?_⟩ <;> rwa [ε.apply_symm_apply]
  calc
    _ = A ∪ ⋃ i ∈ U, (T).ends i := by rw [image_union,hCore,hUnion]
    _ = _ := (native_closed_chamber_eq_compact_and_cusps Δ F hs hd' z hz).symm

variable (Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (F' : Finset (Classes.Primitive Λ))
  (hs₁ : ∀ c ∈ F', InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ c).axis)
    (Ico 0 (Classes.length Λ c)))
  (hd₁ : ∀ c ∈ F', ∀ d ∈ F', c ≠ d → Disjoint (Classes.trace Λ c) (Classes.trace Λ d))
  (z' : ℍ) (hz' : z' ∈ cutOpen Λ F') (hf' : OrbitSurface.area Λ univ ≠ ⊤)

local notation "D'" => pieceGroup Λ F' z'
local notation "C'" => pieceDomain Λ F' z'
local notation "K'" => finiteCutCompactCore Λ F' z' hz'
local notation "M'" => markedCoreBoundary Λ F' hs₁ hd₁ z' hz' hf'
local notation "J'" => markedIndex Λ F' z'
local notation "T'" => actualTargetClosedCylinderEnds Λ F' hs₁ hd₁ z' hz'
local notation "U'" => range (Sum.inr : ParabolicCuspClass D' → J')
local notation "ρ'" => OrbitSurface.projection D'

include hΓ hd hdF in
/-- Two exact closed chambers of the same actual reference type have an
oriented comparison of their complete quotients, matching the prescribed
actual end incidences and the same original closed domains. A genuine
common Möbius germ is available in the interior. -/
theorem exists_native_oriented_labelled_chamber_comparison_preserves_radius {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n) (Q' : PairModel K' M' g n)
    (hValid : 1 ≤ g ∨ 1 ≤ n) (β : J ≃ J') (hβ : β '' U = U') :
    ∃ (H : OrbitSurface D ≃ₜ OrbitSurface D') (G : ℍ ≃ₜ ℍ)
      (a : PSL2) (x : ℍ),
      (∀ i, H '' (T).ends i = (T').ends (β i)) ∧ (T).MapsRadius T' β H ∧
      H '' imageDomain D C = imageDomain D' C' ∧
      IsotopicToIdentity G ∧ x ∈ cutComponent Δ F z ∧
      (∀ᶠ y in 𝓝 x, G y = a • y) ∧
      ∀ p, ρ' (G p) = H (ρ p) := by
  obtain ⟨ε,_,_⟩ := actual_compact_pair_comparison_neck_labels Δ F hs hd' z hz hf Γ hΓ d hd
    (hdF.trans_le fillCut_small) P Q
  obtain ⟨H₀,G₀,E₀,a₀,x₀,hK₀,hEnd₀,hR₀,hIso₀,hIn₀,hStock₀,hGerm₀,hProj₀,hDeck₀⟩ :=
    exists_native_completed_oriented_reference_comparison_preserves_radius Γ hΓ d hd hdF
      Δ F hs hd' z hz hf P Q hValid ε
  obtain ⟨H₁,G₁,E₁,a₁,x₁,hK₁,hEnd₁,hR₁,hIso₁,hIn₁,hStock₁,hGerm₁,hProj₁,hDeck₁⟩ :=
    exists_native_completed_oriented_reference_comparison_preserves_radius Γ hΓ d hd hdF
      Λ F' hs₁ hd₁ z' hz' hf' P Q' hValid (ε.trans β)
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Γ x₀ x₁).mp (hStock₀.trans hStock₁.symm)
  let Act : ℍ ≃ₜ ℍ := Homeomorph.smul (δ : SL(2, ℝ))
  let H := H₀.symm.trans H₁
  let G := G₀.symm.trans (Act.trans G₁)
  have hA : Act x₀ = x₁ := hδ
  have hProj (p : ℍ) : ρ' (G p) = H (ρ p) := by
    change ρ' (G₁ (Act (G₀.symm p))) = H₁ (H₀.symm (ρ p))
    rw [hProj₁,show π (Act (G₀.symm p)) = π (G₀.symm p) from OrbitSurface.projection_smul Γ δ _]
    have h := hProj₀ (G₀.symm p)
    rw [G₀.apply_symm_apply] at h
    rw [h,H₀.symm_apply_apply]
  have hTargetOpen : ρ (G₀ x₀) ∈ interior (imageDomain D C) := by
    have hInside : H₀ (π x₀) ∈ interior A := by
      rw [← hK₀,← H₀.image_interior]
      exact mem_image_of_mem _ hIn₀
    exact (hProj₀ x₀).symm ▸ interior_mono inter_subset_left hInside
  have hx : G₀ x₀ ∈ cutComponent Δ F z := by
    rw [← pieceDomain_interior_eq_component Δ F z hz,← preimage_interior D C (pieceDomain_invariant Δ F z)]
    exact hTargetOpen
  let e : PSL2 := (QuotientGroup.mk (δ : SL(2, ℝ)) : PSL2)
  have hAIso : IsotopicToIdentity Act := psl_smul_isotopicToIdentity e
  have hIso := plane_isotopicToIdentity_composition (plane_isotopicToIdentity_symm hIso₀)
    (plane_isotopicToIdentity_composition hAIso hIso₁)
  let a := a₁ * e * a₀⁻¹
  have hgerm : ∀ᶠ y in 𝓝 (G₀ x₀), G y = a • y := by
    have hT₀ : Tendsto G₀.symm (𝓝 (G₀ x₀)) (𝓝 x₀) := by
      have h := G₀.symm.continuous.continuousAt (x := G₀ x₀)
      change Tendsto G₀.symm (𝓝 (G₀ x₀)) (𝓝 (G₀.symm (G₀ x₀))) at h
      rwa [G₀.symm_apply_apply] at h
    have hT₁ : Tendsto (fun y => Act (G₀.symm y)) (𝓝 (G₀ x₀)) (𝓝 x₁) := by
      have h := Act.continuous.continuousAt (x := x₀)
      change Tendsto Act (𝓝 x₀) (𝓝 (Act x₀)) at h
      rw [hA] at h
      exact h.comp hT₀
    filter_upwards [hT₀.eventually hGerm₀,hT₁.eventually hGerm₁] with y hy₀ hy₁
    have he : G₀.symm y = a₀⁻¹ • y := by
      apply (Homeomorph.smul (α := ℍ) a₀).injective
      change a₀ • G₀.symm y = a₀ • (a₀⁻¹ • y)
      rw [← hy₀,G₀.apply_symm_apply,smul_inv_smul]
    change G₁ (Act (G₀.symm y)) = a • y
    rw [hy₁,he]
    change a₁ • (e • (a₀⁻¹ • y)) = _
    simp only [a,mul_smul]
  have hCancel (B : Set (OrbitSurface Γ)) : H₀.symm '' (H₀ '' B) = B := by
    have he : (H₀.symm ∘ H₀ : OrbitSurface Γ → OrbitSurface Γ) = id :=
      funext H₀.symm_apply_apply
    rw [← image_comp,he,image_id]
  refine ⟨H,G,a,G₀ x₀,?_,?_,?_,hIso,hx,hgerm,hProj⟩
  · intro i
    let c := ε.symm i
    have hEnd := hEnd₀ c
    rw [show ε c = i from ε.apply_symm_apply i] at hEnd
    change (H₁ ∘ H₀.symm) '' (T).ends i = _
    rw [← hEnd,image_comp,hCancel,hEnd₁]
    change (T').ends (β (ε (ε.symm i))) = _
    rw [ε.apply_symm_apply]
  · have hInv := ClosedCylinderEnds.MapsRadius.symm S T ε H₀ hR₀ hEnd₀
    have hRad := ClosedCylinderEnds.MapsRadius.comp T S T' hInv hR₁
    have he : (ε.trans β) ∘ ε.symm = β := funext fun c => congrArg β (ε.apply_symm_apply c)
    rw [he] at hRad
    exact hRad
  · let B := K₀ ∪ ⋃ c ∈ ε ⁻¹' U, (S).ends c
    have hB₀ : H₀ '' B = imageDomain D C := image_reference_selected_body Γ d hd hdF
      Δ F hs hd' z hz ε H₀ hK₀ hEnd₀
    have hU : (ε.trans β) ⁻¹' U' = ε ⁻¹' U := by
      ext c
      change β (ε c) ∈ U' ↔ ε c ∈ U
      rw [← hβ,β.injective.mem_set_image]
    have hB₁ : H₁ '' B = imageDomain D' C' := by
      have h := image_reference_selected_body Γ d hd hdF Λ F' hs₁ hd₁ z' hz'
        (ε.trans β) H₁ hK₁ hEnd₁
      rwa [hU] at h
    change (H₁ ∘ H₀.symm) '' imageDomain D C = _
    rw [← hB₀,image_comp,hCancel,hB₁]

include hΓ hd hdF in
/-- The original pairwise labelled, oriented native chamber comparison. -/
theorem exists_native_oriented_labelled_chamber_comparison {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n) (Q' : PairModel K' M' g n)
    (hValid : 1 ≤ g ∨ 1 ≤ n) (β : J ≃ J') (hβ : β '' U = U') :
    ∃ (H : OrbitSurface D ≃ₜ OrbitSurface D') (G : ℍ ≃ₜ ℍ)
      (a : PSL2) (x : ℍ),
      (∀ i, H '' (T).ends i = (T').ends (β i)) ∧
      H '' imageDomain D C = imageDomain D' C' ∧
      IsotopicToIdentity G ∧ x ∈ cutComponent Δ F z ∧
      (∀ᶠ y in 𝓝 x, G y = a • y) ∧
      ∀ p, ρ' (G p) = H (ρ p) := by
  obtain ⟨H,G,a,x,hEnds,_,hBody,hIso,hInside,hGerm,hProj⟩ :=
    exists_native_oriented_labelled_chamber_comparison_preserves_radius Γ hΓ d hd hdF
      Δ F hs hd' z hz hf Λ F' hs₁ hd₁ z' hz' hf' P Q Q' hValid β hβ
  exact ⟨H,G,a,x,hEnds,hBody,hIso,hInside,hGerm,hProj⟩

end WP.V5.Local.MarkedReference
