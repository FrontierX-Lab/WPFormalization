import Papers.WP.Proof.Local.GenuineCutModuli.OriginalStockRelativeCuspMarking
import Papers.WP.Proof.Local.GenuineCutModuli.NativeCompletedOrientedReference

/-! Conjugating a genuine relative stock marking through the original
completed chamber coordinates fixes its actual closed physical boundary. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps PhysicalCuspLabels WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Topology WP.Topology.StandardOrientable

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hf : OrbitSurface.area Γ univ ≠ ⊤) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut)
  (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd₀ : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "U" => cutComponent Δ F z
local notation "I" => imageDomain D C
local notation "A" => actualTargetCompactSet Δ F z hz
local notation "S" => actualClosedCuspCylinders Γ d hd (hdF.trans_le fillCut_small)
local notation "T" => actualTargetClosedCylinderEnds Δ F hs hd₀ z hz
local notation "π" => OrbitSurface.projection Γ
local notation "ρ" => OrbitSurface.projection D
local notation "P" c:max => (cuspClassPrimitive Γ c).val

include hf in
/-- Every genuine labelled stock marking can be realized inside its
completed original chamber with the same exact based action, and with
its actual physical boundary fixed pointwise. -/
theorem exists_original_closed_chamber_marking_fix_boundary
    (β : ParabolicCuspClass Γ ≃ markedIndex Δ F z)
    (H₀ : OrbitSurface Γ ≃ₜ OrbitSurface D) (G₀ : ℍ ≃ₜ ℍ) (E₀ : Γ ≃* D)
    (hEnds : ∀ c, H₀ '' (S).ends c = (T).ends (β c))
    (hG₀ : IsotopicToIdentity G₀)
    (hProj₀ : ∀ x, ρ (G₀ x) = H₀ (π x))
    (hDeck₀ : ∀ (a : Γ) x, G₀ (a • x) = E₀ a • G₀ x)
    (G₁ : ℍ ≃ₜ ℍ) (hG₁ : IsotopicToIdentity G₁) (M : MulAut Γ)
    (hDeck₁ : ∀ (a : Γ) x, G₁ (a • x) = M a • G₁ x)
    (hLabel : ∀ c : ParabolicCuspClass Γ, ∃ a : Γ,
      M (P c) = a*(P c)*a⁻¹ ∨ M (P c) = a*(P c)⁻¹*a⁻¹) :
    ∃ (f : Space D C ≃ₜ Space D C) (G : ℍ ≃ₜ ℍ),
      IsotopicToIdentity G ∧ MapsTo G U U ∧ MapsTo G C C ∧
      (∀ x : Space D C, x.val ∈ frontier I → f x = x) ∧
      (∀ (x : C) (hx : G x.val ∈ C), f (restrictedProjection D C x) =
        restrictedProjection D C ⟨G x.val,hx⟩) ∧
      ∀ (a : D) x, G (a • x) = E₀ (M (E₀.symm a)) • G x := by
  obtain ⟨H₁,G₂,hG₂,hDeck₂,hProj₂,hFix⟩ :=
    exists_original_stock_relative_cusp_marking Γ hf G₁ hG₁ M hDeck₁ hLabel d hd hdF
  let H := H₀.symm.trans (H₁.trans H₀)
  let G := G₀.symm.trans (G₂.trans G₀)
  have hGIso : IsotopicToIdentity G :=
    plane_isotopicToIdentity_composition (plane_isotopicToIdentity_symm hG₀)
      (plane_isotopicToIdentity_composition hG₂ hG₀)
  have hInvProj (x : ℍ) : π (G₀.symm x) = H₀.symm (ρ x) := by
    apply H₀.injective
    rw [H₀.apply_symm_apply,← hProj₀,G₀.apply_symm_apply]
  have hProj (x : ℍ) : ρ (G x) = H (ρ x) := by
    change ρ (G₀ (G₂ (G₀.symm x))) = H₀ (H₁ (H₀.symm (ρ x)))
    rw [hProj₀,hProj₂,hInvProj]
  have hInvDeck (a : D) (x : ℍ) : G₀.symm (a • x) = E₀.symm a • G₀.symm x := by
    apply G₀.injective
    rw [G₀.apply_symm_apply,hDeck₀,G₀.apply_symm_apply,E₀.apply_symm_apply]
  have hDeck (a : D) (x : ℍ) : G (a • x) = E₀ (M (E₀.symm a)) • G x := by
    change G₀ (G₂ (G₀.symm (a • x))) = _
    rw [hInvDeck,hDeck₂,hDeck₀]
    rfl
  have hEnd (j : markedIndex Δ F z) (x : OrbitSurface D) (hx : x ∈ (T).ends j) : H x = x := by
    let c := β.symm j
    have hOne : x ∈ H₀ '' (S).ends c := by
      rw [hEnds,β.apply_symm_apply]
      exact hx
    obtain ⟨y,hy,rfl⟩ := hOne
    change H₀ (H₁ (H₀.symm (H₀ y))) = H₀ y
    rw [H₀.symm_apply_apply,hFix c hy]
    rfl
  have hOutside : EqOn H id Iᶜ := by
    intro x hx
    have hCover : x ∈ A ∪ (⋃ j, (T).ends j) := (T).covers.symm ▸ mem_univ x
    rcases hCover with hK | hK
    · exact (hx hK.1).elim
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hK
      exact hEnd j x hj
  have hPres (x : OrbitSurface D) : x ∈ I ↔ H x ∈ I := by
    constructor
    · intro hx
      by_contra h
      have he : H (H x) = H x := hOutside h
      exact h ((H.injective he).symm ▸ hx)
    · intro hx
      by_contra h
      have he : H x = x := hOutside h
      exact h (he ▸ hx)
  have hImage : H '' I = I := by
    ext x
    rw [H.image_eq_preimage_symm]
    change H.symm x ∈ I ↔ x ∈ I
    simpa only [H.apply_symm_apply] using hPres (H.symm x)
  have hInterior : H '' interior I = interior I := by rw [H.image_interior,hImage]
  have hClosed : MapsTo G C C := by
    have hC := preimage_imageDomain D C (pieceDomain_invariant Δ F z)
    rw [← hC]
    intro x hx
    change ρ (G x) ∈ I
    rw [hProj]
    exact (hPres _).mp hx
  have hOpen : MapsTo G U U := by
    rw [← pieceDomain_interior_eq_component Δ F z hz,← preimage_interior D C (pieceDomain_invariant Δ F z)]
    intro x hx
    change ρ (G x) ∈ interior I
    rw [hProj,← hInterior]
    exact mem_image_of_mem H hx
  let f := H.subtype hPres
  refine ⟨f,G,hGIso,hOpen,hClosed,?_,?_,hDeck⟩
  · intro x hx
    apply Subtype.ext
    have hSet := closure_minimal (s := Iᶜ) (t := {x | H x = x})
      hOutside (isClosed_eq H.continuous continuous_id)
    have hx' : x.val ∈ frontier Iᶜ := by rwa [frontier_compl]
    exact hSet (frontier_subset_closure hx')
  · intro x hx
    exact Subtype.ext (hProj x.val).symm

end WP.V5.Local.MarkedReference
