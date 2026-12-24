import Papers.WP.Proof.Topology.ActualFiniteCutSameImageTransporter

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.RegionCompletion

open PrimitiveAxisBridge ConvexDomain OriginalBD IntrinsicBoundary
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicCompletionGeometry

variable (Δ : Subgroup SL(2, ℝ))
variable (F₁ F₂ : Finset (Classes.Primitive Δ)) (z₁ z₂ : ℍ)
local notation "U₁" => cutComponent Δ F₁ z₁
local notation "U₂" => cutComponent Δ F₂ z₂
local notation "C₁" => pieceDomain Δ F₁ z₁
local notation "C₂" => pieceDomain Δ F₂ z₂
local notation "Γ₁" => pieceGroup Δ F₁ z₁
local notation "Γ₂" => pieceGroup Δ F₂ z₂

theorem groupConjugacy_smul (γ : Δ) (hU : (fun p : ℍ => γ • p) '' U₁ = U₂)
    (η : Γ₁) (x : ℍ) :
    componentGroupConjugacy Δ F₁ F₂ z₁ z₂ γ hU η • (γ • x) = γ • (η • x) := by
  change ((γ : SL(2, ℝ)) * (η : SL(2, ℝ)) * (γ : SL(2, ℝ))⁻¹) •
    ((γ : SL(2, ℝ)) • x) = (γ : SL(2, ℝ)) • ((η : SL(2, ℝ)) • x)
  rw [mul_smul, mul_smul, inv_smul_smul]

/-- The map is constructed on the existing whole orbit carriers using exact quotient fibers. -/
def orbitConjugacyMap (γ : Δ) (hU : (fun p : ℍ => γ • p) '' U₁ = U₂) :
    OrbitSurface Γ₁ → OrbitSurface Γ₂ := by
  refine Quotient.lift (fun x : ℍ => OrbitSurface.projection Γ₂ (γ • x)) ?_
  intro x y hxy
  obtain ⟨η, hη⟩ := (OrbitSurface.projection_eq_iff Γ₁ x y).mp (Quotient.sound hxy)
  apply (OrbitSurface.projection_eq_iff Γ₂ _ _).mpr
  refine ⟨componentGroupConjugacy Δ F₁ F₂ z₁ z₂ γ hU η, ?_⟩
  rw [groupConjugacy_smul, hη]

theorem orbitConjugacyMap_project (γ : Δ) (hU : (fun p : ℍ => γ • p) '' U₁ = U₂) (x : ℍ) :
    orbitConjugacyMap Δ F₁ F₂ z₁ z₂ γ hU (OrbitSurface.projection Γ₁ x) =
      OrbitSurface.projection Γ₂ (γ • x) := rfl

theorem orbitConjugacyMap_left_inv (γ : Δ) (hU : (fun p : ℍ => γ • p) '' U₁ = U₂)
    (p : OrbitSurface Γ₁) :
    orbitConjugacyMap Δ F₂ F₁ z₂ z₁ γ⁻¹
      (translated_component_inverse Δ F₁ F₂ z₁ z₂ γ hU)
      (orbitConjugacyMap Δ F₁ F₂ z₁ z₂ γ hU p) = p := by
  obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective Γ₁ p
  rw [orbitConjugacyMap_project, orbitConjugacyMap_project, inv_smul_smul]

variable [DiscreteTopology Δ]

/-- The inequality uses an attained minimum in the original orbit metric, not a new metric. -/
theorem orbitConjugacyMap_dist_le (γ : Δ) (hU : (fun p : ℍ => γ • p) '' U₁ = U₂)
    (p q : OrbitSurface Γ₁) :
    dist (orbitConjugacyMap Δ F₁ F₂ z₁ z₂ γ hU p)
      (orbitConjugacyMap Δ F₁ F₂ z₁ z₂ γ hU q) ≤ dist p q := by
  obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective Γ₁ p
  obtain ⟨y, rfl⟩ := OrbitSurface.projection_surjective Γ₁ q
  rw [orbitConjugacyMap_project, orbitConjugacyMap_project]
  obtain ⟨η, he⟩ := OrbitSurface.exists_dist_projection_eq Γ₁ x y
  calc
    _ ≤ dist (γ • x) ((componentGroupConjugacy Δ F₁ F₂ z₁ z₂ γ hU η) • (γ • y)) :=
      OrbitSurface.orbitDistance_le_translate Γ₂ _ _ _
    _ = dist x (η • y) := by
      rw [groupConjugacy_smul]
      exact (OrbitSurface.isometry_action Δ γ).dist_eq _ _
    _ = _ := he.symm

/-- A genuine full-orbit isometry is built with the actual inverse transporter. -/
def orbitConjugacy (γ : Δ) (hU : (fun p : ℍ => γ • p) '' U₁ = U₂) :
    OrbitSurface Γ₁ ≃ᵢ OrbitSurface Γ₂ where
  toFun := orbitConjugacyMap Δ F₁ F₂ z₁ z₂ γ hU
  invFun := orbitConjugacyMap Δ F₂ F₁ z₂ z₁ γ⁻¹
    (translated_component_inverse Δ F₁ F₂ z₁ z₂ γ hU)
  left_inv := orbitConjugacyMap_left_inv Δ F₁ F₂ z₁ z₂ γ hU
  right_inv p := by
    obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective Γ₂ p
    rw [orbitConjugacyMap_project, orbitConjugacyMap_project, smul_inv_smul]
  isometry_toFun := Isometry.of_dist_eq fun p q => le_antisymm
    (orbitConjugacyMap_dist_le Δ F₁ F₂ z₁ z₂ γ hU p q) (by
      have he := orbitConjugacyMap_dist_le Δ F₂ F₁ z₂ z₁ γ⁻¹
        (translated_component_inverse Δ F₁ F₂ z₁ z₂ γ hU)
        (orbitConjugacyMap Δ F₁ F₂ z₁ z₂ γ hU p)
        (orbitConjugacyMap Δ F₁ F₂ z₁ z₂ γ hU q)
      simpa only [orbitConjugacyMap_left_inv] using he)

theorem orbitConjugacy_mem_domain (γ : Δ) (hU : (fun p : ℍ => γ • p) '' U₁ = U₂)
    (p : Space Γ₁ C₁) : orbitConjugacy Δ F₁ F₂ z₁ z₂ γ hU p.val ∈ imageDomain Γ₂ C₂ := by
  obtain ⟨x, hx, he⟩ := p.property
  change orbitConjugacyMap Δ F₁ F₂ z₁ z₂ γ hU p.val ∈ _
  rw [← he, orbitConjugacyMap_project]
  exact ⟨γ • x, (translated_domain Δ F₁ F₂ z₁ z₂ γ hU).subset ⟨x, hx, rfl⟩, rfl⟩

/-- Restriction is to the same actual closed orbit-image subtypes, preserving all distances. -/
def closedPieceConjugacy (γ : Δ) (hU : (fun p : ℍ => γ • p) '' U₁ = U₂) :
    Space Γ₁ C₁ ≃ᵢ Space Γ₂ C₂ where
  toFun p := ⟨orbitConjugacy Δ F₁ F₂ z₁ z₂ γ hU p.val,
    orbitConjugacy_mem_domain Δ F₁ F₂ z₁ z₂ γ hU p⟩
  invFun p := ⟨orbitConjugacy Δ F₂ F₁ z₂ z₁ γ⁻¹
    (translated_component_inverse Δ F₁ F₂ z₁ z₂ γ hU) p.val,
    orbitConjugacy_mem_domain Δ F₂ F₁ z₂ z₁ γ⁻¹
      (translated_component_inverse Δ F₁ F₂ z₁ z₂ γ hU) p⟩
  left_inv p := Subtype.ext (orbitConjugacyMap_left_inv Δ F₁ F₂ z₁ z₂ γ hU p.val)
  right_inv p := by
    apply Subtype.ext
    change orbitConjugacyMap Δ F₁ F₂ z₁ z₂ γ hU
      (orbitConjugacyMap Δ F₂ F₁ z₂ z₁ γ⁻¹
        (translated_component_inverse Δ F₁ F₂ z₁ z₂ γ hU) p.val) = p.val
    obtain ⟨x, hx⟩ := OrbitSurface.projection_surjective Γ₂ p.val
    rw [← hx, orbitConjugacyMap_project, orbitConjugacyMap_project, smul_inv_smul]
  isometry_toFun p q := (orbitConjugacy Δ F₁ F₂ z₁ z₂ γ hU).isometry p.val q.val

/-- The closed-piece point triangle is stated on the actual domain, never outside it. -/
theorem closedPieceConjugacy_project (γ : Δ) (hU : (fun p : ℍ => γ • p) '' U₁ = U₂)
    (x : C₁) :
    closedPieceConjugacy Δ F₁ F₂ z₁ z₂ γ hU (restrictedProjection Γ₁ C₁ x) =
      restrictedProjection Γ₂ C₂
        ⟨γ • x.val, (translated_domain Δ F₁ F₂ z₁ z₂ γ hU).subset ⟨x.val, x.property, rfl⟩⟩ := rfl

theorem closedPieceConjugacy_ambient (γ : Δ) (hU : (fun p : ℍ => γ • p) '' U₁ = U₂)
    (p : Space Γ₁ C₁) :
    closedPieceAmbientMap Δ F₂ z₂ (closedPieceConjugacy Δ F₁ F₂ z₁ z₂ γ hU p) =
      closedPieceAmbientMap Δ F₁ z₁ p := by
  obtain ⟨x, rfl⟩ := restrictedProjection_surjective Γ₁ C₁ p
  change OrbitSurface.projection Δ (γ • x.val) = OrbitSurface.projection Δ x.val
  exact OrbitSurface.projection_smul Δ γ x.val

theorem closedPieceConjugacy_boundary (γ : Δ) (hU : (fun p : ℍ => γ • p) '' U₁ = U₂)
    (p : Space Γ₁ C₁) : p ∈ boundary Γ₁ C₁ ↔
      closedPieceConjugacy Δ F₁ F₂ z₁ z₂ γ hU p ∈ boundary Γ₂ C₂ := by
  obtain ⟨x, rfl⟩ := restrictedProjection_surjective Γ₁ C₁ p
  change OrbitSurface.projection Γ₁ x.val ∈ frontier (imageDomain Γ₁ C₁) ↔
    OrbitSurface.projection Γ₂ (γ • x.val) ∈ frontier (imageDomain Γ₂ C₂)
  change x.val ∈ OrbitSurface.projection Γ₁ ⁻¹' frontier (imageDomain Γ₁ C₁) ↔
    (γ • x.val) ∈ OrbitSurface.projection Γ₂ ⁻¹' frontier (imageDomain Γ₂ C₂)
  rw [preimage_frontier Γ₁ C₁ (pieceDomain_invariant Δ F₁ z₁),
    preimage_frontier Γ₂ C₂ (pieceDomain_invariant Δ F₂ z₂)]
  have he := (Homeomorph.smul γ).image_frontier C₁
  change (fun p : ℍ => γ • p) '' frontier C₁ =
    frontier ((fun p : ℍ => γ • p) '' C₁) at he
  rw [translated_domain Δ F₁ F₂ z₁ z₂ γ hU] at he
  constructor
  · intro hx
    exact he.subset ⟨x.val, hx, rfl⟩
  · intro hx
    obtain ⟨y, hy, hxy⟩ := he.symm ▸ hx
    exact (OrbitSurface.isometry_action Δ γ).injective hxy ▸ hy

variable [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hz₁ : z₁ ∈ cutOpen Δ F₁) (hz₂ : z₂ ∈ cutOpen Δ F₂)
variable (hs₁ : ∀ c ∈ F₁, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd₁ : ∀ c ∈ F₁, ∀ d ∈ F₁, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (hs₂ : ∀ c ∈ F₂, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd₂ : ∀ c ∈ F₂, ∀ d ∈ F₂, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "P₁" => intrinsicPiece Δ F₁ z₁ hz₁ hf hs₁ hd₁
local notation "P₂" => intrinsicPiece Δ F₂ z₂ hz₂ hf hs₂ hd₂

theorem sameImage_open_image
    (hΩ : (P₁).point '' intrinsicInterior (P₁).model =
      (P₂).point '' intrinsicInterior (P₂).model) :
    ambientComponentImage Δ F₁ z₁ = ambientComponentImage Δ F₂ z₂ := by
  change closedPieceAmbientMap Δ F₁ z₁ ''
    intrinsicInterior (borderedGeometry Δ F₁ z₁ hz₁ hf hs₁ hd₁) =
      closedPieceAmbientMap Δ F₂ z₂ ''
        intrinsicInterior (borderedGeometry Δ F₂ z₂ hz₂ hf hs₂ hd₂) at hΩ
  simpa only [ambient_image_interior] using hΩ

/-- The original completion interface, under exactly its same-image trigger, for actual creators. -/
def sameImageCompletion
    (hΩ : (P₁).point '' intrinsicInterior (P₁).model =
      (P₂).point '' intrinsicInterior (P₂).model) : SameImageCompletionData P₁ P₂ := by
  let hΩ' := sameImage_open_image Δ F₁ F₂ z₁ z₂ hf hz₁ hz₂ hs₁ hd₁ hs₂ hd₂ hΩ
  let γ := sameImageTransporter Δ F₁ F₂ z₁ z₂ hz₁ hΩ'
  let hU := sameImageTransporter_spec Δ F₁ F₂ z₁ z₂ hz₁ hΩ'
  refine { point := closedPieceConjugacy Δ F₁ F₂ z₁ z₂ γ hU
           ambient := closedPieceConjugacy_ambient Δ F₁ F₂ z₁ z₂ γ hU
           boundary := ?_ }
  intro p
  change p ∈ intrinsicBoundary (borderedGeometry Δ F₁ z₁ hz₁ hf hs₁ hd₁) ↔
    closedPieceConjugacy Δ F₁ F₂ z₁ z₂ γ hU p ∈
      intrinsicBoundary (borderedGeometry Δ F₂ z₂ hz₂ hf hs₂ hd₂)
  rw [intrinsicBoundary_eq, intrinsicBoundary_eq]
  exact closedPieceConjugacy_boundary Δ F₁ F₂ z₁ z₂ γ hU p

theorem sameImageCompletion_fields
    (hΩ : (P₁).point '' intrinsicInterior (P₁).model =
      (P₂).point '' intrinsicInterior (P₂).model) :
    let hΩ' := sameImage_open_image Δ F₁ F₂ z₁ z₂ hf hz₁ hz₂ hs₁ hd₁ hs₂ hd₂ hΩ
    let γ := sameImageTransporter Δ F₁ F₂ z₁ z₂ hz₁ hΩ'
    let hU := sameImageTransporter_spec Δ F₁ F₂ z₁ z₂ hz₁ hΩ'
    (sameImageCompletion Δ F₁ F₂ z₁ z₂ hf hz₁ hz₂ hs₁ hd₁ hs₂ hd₂ hΩ).point =
      closedPieceConjugacy Δ F₁ F₂ z₁ z₂ γ hU := rfl

end WP.Geometry.HyperbolicModel.FiniteCut.RegionCompletion
