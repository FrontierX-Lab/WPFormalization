import Papers.WP.Proof.Local.GenuineCutModuli.OriginalClosedChamberRelativeMarking
import Papers.WP.Proof.Local.MarkedReference.ActualEndDeckTransport

/-! A prescribed geometric action on the actual completed chamber admits a
relative representative as soon as it retains every actual end word. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set Function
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
local notation "S" => actualClosedCuspCylinders Γ d hd (hdF.trans_le fillCut_small)
local notation "T" => actualTargetClosedCylinderEnds Δ F hs hd₀ z hz
local notation "π" => OrbitSurface.projection Γ
local notation "ρ" => OrbitSurface.projection D
local notation "p" c:max => (cuspClassPrimitive Γ c).val
local notation "q" j:max => markedEndDeck Δ F hs hd₀ z hz j

private def signedConjugate {J : Type*} [Group J] (a b : J) : Prop :=
  ∃ e : J, a = e*b*e⁻¹ ∨ a = e*b⁻¹*e⁻¹

private theorem signedConjugate_symm {J : Type*} [Group J] {a b : J}
    (h : signedConjugate a b) : signedConjugate b a := by
  obtain ⟨e,he | he⟩ := h
  · exact ⟨e⁻¹,Or.inl (by rw [he]; group)⟩
  · exact ⟨e⁻¹,Or.inr (by rw [he]; group)⟩

private theorem signedConjugate_trans {J : Type*} [Group J] {a b c : J}
    (h₁ : signedConjugate a b) (h₂ : signedConjugate b c) : signedConjugate a c := by
  obtain ⟨x,hx | hx⟩ := h₁ <;> obtain ⟨y,hy | hy⟩ := h₂
  · exact ⟨x*y,Or.inl (by rw [hx,hy]; group)⟩
  · exact ⟨x*y,Or.inr (by rw [hx,hy]; group)⟩
  · exact ⟨x*y,Or.inr (by rw [hx,hy]; group)⟩
  · exact ⟨x*y,Or.inl (by rw [hx,hy]; group)⟩

private theorem signedConjugate_map {J L : Type*} [Group J] [Group L]
    (e : J ≃* L) {a b : J} (h : signedConjugate a b) : signedConjugate (e a) (e b) := by
  obtain ⟨x,hx | hx⟩ := h
  · exact ⟨e x,Or.inl (by simpa only [map_mul,map_inv] using congrArg e hx)⟩
  · exact ⟨e x,Or.inr (by simpa only [map_mul,map_inv] using congrArg e hx)⟩

/-- Two based transports of the same original primitive word give
the specified signed conjugacy under their relative deck comparison. -/
theorem signed_primitive_class_transported_of_common_word
    {J K J₂ : Type*} [Group J] [Group K] [Group J₂] (E : J ≃* K) (M : J ≃* J₂)
    (a : J) (b : K) (c : J₂)
    (hE : ∃ u : K, E a = u * b * u⁻¹ ∨ E a = u * b⁻¹ * u⁻¹)
    (hM : ∃ u : J₂, M a = u * c * u⁻¹ ∨ M a = u * c⁻¹ * u⁻¹) :
    ∃ u : J₂, M (E.symm b) = u * c * u⁻¹ ∨ M (E.symm b) = u * c⁻¹ * u⁻¹ := by
  have h := signedConjugate_map (E.symm.trans M) (signedConjugate_symm hE)
  have h' : signedConjugate (M (E.symm b)) (M a) := by
    simpa only [MulEquiv.trans_apply,MulEquiv.symm_apply_apply] using h
  exact signedConjugate_trans h' hM

include hf in
/-- A complete oriented marking of a native chamber with fixed labelled
primitive end classes has a pointwise boundary-fixed representative
having exactly the originally prescribed based deck action. -/
theorem exists_original_closed_chamber_with_prescribed_deck_action
    (β : ParabolicCuspClass Γ ≃ markedIndex Δ F z)
    (H₀ : OrbitSurface Γ ≃ₜ OrbitSurface D) (G₀ : ℍ ≃ₜ ℍ) (E₀ : Γ ≃* D)
    (hEnds : ∀ c, H₀ '' (S).ends c = (T).ends (β c))
    (hG₀ : IsotopicToIdentity G₀)
    (hProj₀ : ∀ x, ρ (G₀ x) = H₀ (π x))
    (hDeck₀ : ∀ (a : Γ) x, G₀ (a • x) = E₀ a • G₀ x)
    (G : ℍ ≃ₜ ℍ) (hG : IsotopicToIdentity G) (A : MulAut D)
    (hA : ∀ (a : D) x, G (a • x) = A a • G x)
    (hLabel : ∀ j : markedIndex Δ F z, ∃ a : D,
      A (q j) = a*(q j)*a⁻¹ ∨ A (q j) = a*(q j)⁻¹*a⁻¹) :
    ∃ (f : Space D C ≃ₜ Space D C) (L : ℍ ≃ₜ ℍ),
      IsotopicToIdentity L ∧ MapsTo L U U ∧ MapsTo L C C ∧
      (∀ x : Space D C, x.val ∈ frontier I → f x = x) ∧
      (∀ (x : C) (hx : L x.val ∈ C), f (restrictedProjection D C x) =
        restrictedProjection D C ⟨L x.val,hx⟩) ∧
      ∀ (a : D) x, L (a • x) = A a • L x := by
  let M : MulAut Γ := E₀.trans (A.trans E₀.symm)
  let G₁ := G₀.trans (G.trans G₀.symm)
  have hG₁ : IsotopicToIdentity G₁ :=
    plane_isotopicToIdentity_composition hG₀
      (plane_isotopicToIdentity_composition hG (plane_isotopicToIdentity_symm hG₀))
  have hInv (a : D) (x : ℍ) : G₀.symm (a • x) = E₀.symm a • G₀.symm x := by
    apply G₀.injective
    rw [G₀.apply_symm_apply,hDeck₀,G₀.apply_symm_apply,E₀.apply_symm_apply]
  have hDeck₁ (a : Γ) (x : ℍ) : G₁ (a • x) = M a • G₁ x := by
    change G₀.symm (G (G₀ (a • x))) = _
    rw [hDeck₀,hA,hInv]
    rfl
  have hWord (c : ParabolicCuspClass Γ) : signedConjugate (M (p c)) (p c) := by
    have h₀ : signedConjugate (E₀ (p c)) (q (β c)) :=
      lift_transports_actual_closed_end_generator Γ d hd (hdF.trans_le fillCut_small) c
        Δ F hs hd₀ z hz (β c) H₀ G₀ E₀ hProj₀ hDeck₀ 0
        (fun w _ => by
          have hp := mem_image_of_mem H₀ w.property
          rw [hEnds] at hp
          exact hp)
    have h₁ := signedConjugate_map A h₀
    have h₂ : signedConjugate (A (q (β c))) (q (β c)) := hLabel (β c)
    change signedConjugate (E₀.symm (A (E₀ (p c)))) (p c)
    simpa only [E₀.symm_apply_apply] using
      signedConjugate_map E₀.symm (signedConjugate_trans h₁
        (signedConjugate_trans h₂ (signedConjugate_symm h₀)))
  obtain ⟨f,L,hL,hOpen,hClosed,hFix,hProj,hDeck⟩ :=
    exists_original_closed_chamber_marking_fix_boundary Γ hf d hd hdF Δ F hs hd₀ z hz
      β H₀ G₀ E₀ hEnds hG₀ hProj₀ hDeck₀ G₁ hG₁ M hDeck₁ hWord
  refine ⟨f,L,hL,hOpen,hClosed,hFix,hProj,fun a x => ?_⟩
  have ha := hDeck a x
  change L (a • x) = E₀ (E₀.symm (A (E₀ (E₀.symm a)))) • L x at ha
  simpa only [E₀.apply_symm_apply] using ha

end WP.V5.Local.MarkedReference
