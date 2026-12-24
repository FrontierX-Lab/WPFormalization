import Papers.WP.Proof.Local.GenuineCutModuli.NativeOrientedAngularChamberData
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalClosedChamberArbitraryAction
import Papers.WP.Proof.Local.GenuineCutModuli.ActualCuffLiftedPhase

/-! Correct the based deck action of the native angular comparison
while keeping every downstairs physical cuff parameter exactly fixed. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps PhysicalCuspLabels WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Topology

private theorem image_pieceDomain_of_equivariant_projection
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
    (F' : Finset (Classes.Primitive Λ)) (z' : ℍ)
    (f : Space (pieceGroup Δ F z) (pieceDomain Δ F z) ≃ₜ
      Space (pieceGroup Λ F' z') (pieceDomain Λ F' z'))
    (G : ℍ ≃ₜ ℍ) (E : pieceGroup Δ F z ≃* pieceGroup Λ F' z')
    (hProj : ∀ p : pieceDomain Δ F z,
      OrbitSurface.projection (pieceGroup Λ F' z') (G p.val) =
        (f (restrictedProjection (pieceGroup Δ F z) (pieceDomain Δ F z) p)).val)
    (hDeck : ∀ (a : pieceGroup Δ F z) y, G (a • y) = E a • G y) :
    G '' pieceDomain Δ F z = pieceDomain Λ F' z' := by
  let D := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  let D' := pieceGroup Λ F' z'
  let C' := pieceDomain Λ F' z'
  have hMaps : MapsTo G C C' := by
    intro y hy
    have h := (f (restrictedProjection D C ⟨y,hy⟩)).property
    change (f (restrictedProjection D C ⟨y,hy⟩)).val ∈ imageDomain D' C' at h
    rw [← hProj] at h
    change G y ∈ OrbitSurface.projection D' ⁻¹' imageDomain D' C' at h
    rwa [preimage_imageDomain D' C' (pieceDomain_invariant Λ F' z')] at h
  refine Subset.antisymm (image_subset_iff.mpr hMaps) ?_
  intro y hy
  obtain ⟨p,hp⟩ := f.surjective (restrictedProjection D' C' ⟨y,hy⟩)
  obtain ⟨x,hx⟩ := restrictedProjection_surjective D C p
  have hxy := hProj x
  rw [hx,hp] at hxy
  obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff D' (G x.val) y).mp hxy
  let u := E.symm a
  refine ⟨u • x.val,pieceDomain_invariant Δ F z u _ x.property,?_⟩
  rw [hDeck,E.apply_symm_apply,ha]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hf : OrbitSurface.area Γ univ ≠ ⊤) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut)
  (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd₀ : ∀ c ∈ F, ∀ e ∈ F, c ≠ e → Disjoint (Classes.trace Δ c) (Classes.trace Δ e))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (F' : Finset (Classes.Primitive Λ))
  (hs₁ : ∀ c ∈ F', InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ c).axis)
    (Ico 0 (Classes.length Λ c)))
  (hd₁ : ∀ c ∈ F', ∀ e ∈ F', c ≠ e → Disjoint (Classes.trace Λ c) (Classes.trace Λ e))
  (z' : ℍ) (hz' : z' ∈ cutOpen Λ F')

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space D C
local notation "D'" => pieceGroup Λ F' z'
local notation "C'" => pieceDomain Λ F' z'
local notation "X'" => Space D' C'
local notation "π" => OrbitSurface.projection Γ
local notation "ρ'" => OrbitSurface.projection D'
local notation "p" => restrictedProjection D C
local notation "p'" => restrictedProjection D' C'
local notation "S" => actualClosedCuspCylinders Γ d hd (hdF.trans_le fillCut_small)
local notation "T'" => actualTargetClosedCylinderEnds Λ F' hs₁ hd₁ z' hz'
local notation "q'" j:max => markedEndDeck Λ F' hs₁ hd₁ z' hz' j

include hf in
/-- Realize the exact given geometric word transport on the closed native
chamber. The original angular circle map stays unchanged pointwise. -/
theorem exists_original_exact_closed_chamber_comparison
    (β : ParabolicCuspClass Γ ≃ markedIndex Λ F' z')
    (H₀ : OrbitSurface Γ ≃ₜ OrbitSurface D') (G₀ : ℍ ≃ₜ ℍ) (E₀ : Γ ≃* D')
    (hEnds : ∀ c, H₀ '' (S).ends c = (T').ends (β c))
    (hG₀ : IsotopicToIdentity G₀)
    (hProj₀ : ∀ x, ρ' (G₀ x) = H₀ (π x))
    (hDeck₀ : ∀ (a : Γ) x, G₀ (a • x) = E₀ a • G₀ x)
    (f : X ≃ₜ X') (G : ℍ ≃ₜ ℍ) (E : D ≃* D') (hG : IsotopicToIdentity G)
    (hProj : ∀ x : C, ρ' (G x.val) = (f (p x)).val)
    (hDeck : ∀ (a : D) y, G (a • y) = E a • G y)
    (L : ℍ ≃ₜ ℍ) (M : D ≃* D') (hL : IsotopicToIdentity L)
    (hMark : ∀ (a : D) y, L (a • y) = M a • L y)
    (hLabel : ∀ j : markedIndex Λ F' z', ∃ a : D',
      M (E.symm (q' j)) = a * (q' j) * a⁻¹ ∨ M (E.symm (q' j)) = a * (q' j)⁻¹ * a⁻¹) :
    ∃ (f' : X ≃ₜ X') (G' : ℍ ≃ₜ ℍ),
      IsotopicToIdentity G' ∧ G' '' C = C' ∧
      (∀ x : X, (f x).val ∈ frontier (imageDomain D' C') → f' x = f x) ∧
      (∀ x : C, ρ' (G' x.val) = (f' (p x)).val) ∧
      ∀ (a : D) y, G' (a • y) = M a • G' y := by
  let A : MulAut D' := E.symm.trans M
  let J := G.symm.trans L
  have hJ : IsotopicToIdentity J :=
    plane_isotopicToIdentity_composition (plane_isotopicToIdentity_symm hG) hL
  have hInv (a : D') (x : ℍ) : G.symm (a • x) = E.symm a • G.symm x := by
    apply G.injective
    rw [G.apply_symm_apply,hDeck,G.apply_symm_apply,E.apply_symm_apply]
  have hAJ (a : D') (x : ℍ) : J (a • x) = A a • J x := by
    change L (G.symm (a • x)) = M (E.symm a) • L (G.symm x)
    rw [hInv,hMark]
  obtain ⟨f₁,G₁,hG₁,_,hClosed,hFix,hProj₁,hDeck₁⟩ :=
    exists_original_closed_chamber_with_prescribed_deck_action Γ hf d hd hdF Λ F' hs₁ hd₁ z' hz'
      β H₀ G₀ E₀ hEnds hG₀ hProj₀ hDeck₀ J hJ A hAJ hLabel
  have hImage := image_pieceDomain_of_equivariant_projection Δ F z Λ F' z' f G E hProj hDeck
  let G' := G.trans G₁
  let f' := f.trans f₁
  have hProj' (x : C) : ρ' (G' x.val) = (f' (p x)).val := by
    have hx : G x.val ∈ C' := hImage ▸ mem_image_of_mem G x.property
    have hx' : G₁ (G x.val) ∈ C' := hClosed hx
    have he : p' ⟨G x.val,hx⟩ = f (p x) := Subtype.ext (hProj x)
    have h := congrArg Subtype.val (hProj₁ ⟨G x.val,hx⟩ hx')
    rw [he] at h
    exact h.symm
  have hDeck' (a : D) (y : ℍ) : G' (a • y) = M a • G' y := by
    change G₁ (G (a • y)) = M a • G₁ (G y)
    rw [hDeck,hDeck₁]
    change M (E.symm (E a)) • G₁ (G y) = _
    rw [E.symm_apply_apply]
  refine ⟨f',G',plane_isotopicToIdentity_composition hG hG₁,?_,?_,hProj',hDeck'⟩
  · exact image_pieceDomain_of_equivariant_projection Δ F z Λ F' z' f' G' M hProj' hDeck'
  · exact fun x hx => hFix (f x) hx

end WP.V5.Local.MarkedReference
