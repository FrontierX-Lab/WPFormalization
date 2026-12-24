import Papers.WP.Proof.Topology.ActualFiniteCutCanonicalRegion

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology Pointwise
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.RegionCompletion

open PrimitiveAxisBridge ConvexDomain

variable (Δ : Subgroup SL(2, ℝ))

/-- Every lift of the actual ambient open image avoids the original cut. -/
theorem ambient_preimage_subset_cutOpen (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    OrbitSurface.projection Δ ⁻¹' ambientComponentImage Δ F z ⊆ cutOpen Δ F := by
  rintro x ⟨y, hy, he⟩
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Δ y x).mp he
  exact hγ ▸ (cutOpen_invariant Δ F γ y).mpr (cutComponent_subset Δ F z hy)

variable (F₁ F₂ : Finset (Classes.Primitive Δ)) (z₁ z₂ : ℍ)
local notation "U₁" => cutComponent Δ F₁ z₁
local notation "U₂" => cutComponent Δ F₂ z₂
local notation "C₁" => pieceDomain Δ F₁ z₁
local notation "C₂" => pieceDomain Δ F₂ z₂
local notation "Γ₁" => pieceGroup Δ F₁ z₁
local notation "Γ₂" => pieceGroup Δ F₂ z₂

/-- An actual common lift point identifies the entire connected chamber, not just its germ. -/
theorem translated_component_subset (γ : Δ) (x : ℍ) (hx : x ∈ U₁) (hγx : γ • x ∈ U₂)
    (hΩ : ambientComponentImage Δ F₁ z₁ ⊆ ambientComponentImage Δ F₂ z₂) :
    (fun p : ℍ => γ • p) '' U₁ ⊆ U₂ := by
  have hp : IsPreconnected ((fun p : ℍ => γ • p) '' U₁) :=
    isPreconnected_connectedComponentIn.image _ (continuous_const_smul γ).continuousOn
  have havoid : (fun p : ℍ => γ • p) '' U₁ ⊆ cutOpen Δ F₂ := by
    rintro _ ⟨y, hy, rfl⟩
    apply ambient_preimage_subset_cutOpen Δ F₂ z₂
    change OrbitSurface.projection Δ (γ • y) ∈ ambientComponentImage Δ F₂ z₂
    rw [OrbitSurface.projection_smul]
    exact hΩ ⟨y, hy, rfl⟩
  have he := cutComponent_eq_of_mem Δ F₂ z₂ (γ • x) hγx
  exact he.symm ▸ hp.subset_connectedComponentIn ⟨x, hx, rfl⟩ havoid

/-- The reverse image equality is proved by the actual inverse group action. -/
theorem translated_component_inverse (γ : Δ)
    (hU : (fun p : ℍ => γ • p) '' U₁ = U₂) :
    (fun p : ℍ => γ⁻¹ • p) '' U₂ = U₁ := by
  rw [← hU, image_image]
  simp only [inv_smul_smul, image_id']

/-- Same actual open ambient image supplies a genuine whole-component deck transporter. -/
theorem exists_sameImageTransporter (hz₁ : z₁ ∈ cutOpen Δ F₁)
    (hΩ : ambientComponentImage Δ F₁ z₁ = ambientComponentImage Δ F₂ z₂) :
    ∃ γ : Δ, (fun p : ℍ => γ • p) '' U₁ = U₂ := by
  obtain ⟨x, hx, he⟩ := hΩ ▸ (show OrbitSurface.projection Δ z₁ ∈
    ambientComponentImage Δ F₁ z₁ from ⟨z₁, mem_cutComponent Δ F₁ z₁ hz₁, rfl⟩)
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Δ z₁ x).mp he.symm
  have hγz : γ • z₁ ∈ U₂ := hγ.symm ▸ hx
  have hfwd := translated_component_subset Δ F₁ F₂ z₁ z₂ γ z₁
    (mem_cutComponent Δ F₁ z₁ hz₁) hγz hΩ.subset
  have hback := translated_component_subset Δ F₂ F₁ z₂ z₁ γ⁻¹ (γ • z₁) hγz
    (by simpa only [inv_smul_smul] using mem_cutComponent Δ F₁ z₁ hz₁) hΩ.symm.subset
  refine ⟨γ, hfwd.antisymm ?_⟩
  intro y hy
  exact ⟨γ⁻¹ • y, hback ⟨y, hy, rfl⟩, smul_inv_smul γ y⟩

def sameImageTransporter (hz₁ : z₁ ∈ cutOpen Δ F₁)
    (hΩ : ambientComponentImage Δ F₁ z₁ = ambientComponentImage Δ F₂ z₂) : Δ :=
  Classical.choose (exists_sameImageTransporter Δ F₁ F₂ z₁ z₂ hz₁ hΩ)

theorem sameImageTransporter_spec (hz₁ : z₁ ∈ cutOpen Δ F₁)
    (hΩ : ambientComponentImage Δ F₁ z₁ = ambientComponentImage Δ F₂ z₂) :
    (fun p : ℍ => sameImageTransporter Δ F₁ F₂ z₁ z₂ hz₁ hΩ • p) '' U₁ = U₂ :=
  Classical.choose_spec (exists_sameImageTransporter Δ F₁ F₂ z₁ z₂ hz₁ hΩ)

theorem translated_domain (γ : Δ) (hU : (fun p : ℍ => γ • p) '' U₁ = U₂) :
    (fun p : ℍ => γ • p) '' C₁ = C₂ :=
  ((Homeomorph.smul γ).image_closure U₁).trans (congrArg closure hU)

/-- The entire actual setwise stabilizers, in the same original Δ, are conjugate. -/
theorem stabilizer_conjugate (γ : Δ) (hU : (fun p : ℍ => γ • p) '' U₁ = U₂) (η : Δ) :
    γ * η * γ⁻¹ ∈ pieceStabilizer Δ F₂ z₂ ↔ η ∈ pieceStabilizer Δ F₁ z₁ := by
  change (γ * η * γ⁻¹) • U₂ = U₂ ↔ η • U₁ = U₁
  change γ • U₁ = U₂ at hU
  rw [← hU]
  simp only [mul_smul, inv_smul_smul]
  constructor
  · intro he
    simpa only [inv_smul_smul] using congrArg (fun S : Set ℍ => γ⁻¹ • S) he
  · exact congrArg (fun S : Set ℍ => γ • S)

theorem conjugate_mem_pieceGroup (γ : Δ) (hU : (fun p : ℍ => γ • p) '' U₁ = U₂) (η : Γ₁) :
    (γ : SL(2, ℝ)) * (η : SL(2, ℝ)) * (γ : SL(2, ℝ))⁻¹ ∈ Γ₂ := by
  obtain ⟨δ, hδ, he⟩ := Subgroup.mem_map.mp η.property
  apply Subgroup.mem_map.mpr
  refine ⟨γ * δ * γ⁻¹, (stabilizer_conjugate Δ F₁ F₂ z₁ z₂ γ hU δ).mpr hδ, ?_⟩
  change ((γ * δ * γ⁻¹ : Δ) : SL(2, ℝ)) = _
  change (δ : SL(2, ℝ)) = (η : SL(2, ℝ)) at he
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using
    congrArg (fun A : SL(2, ℝ) => (γ : SL(2, ℝ)) * A * (γ : SL(2, ℝ))⁻¹) he

/-- Actual group conjugacy is constructed, rather than required as completion input. -/
def componentGroupConjugacy (γ : Δ) (hU : (fun p : ℍ => γ • p) '' U₁ = U₂) : Γ₁ ≃* Γ₂ where
  toFun η := ⟨(γ : SL(2, ℝ)) * η * (γ : SL(2, ℝ))⁻¹,
    conjugate_mem_pieceGroup Δ F₁ F₂ z₁ z₂ γ hU η⟩
  invFun η := ⟨((γ⁻¹ : Δ) : SL(2, ℝ)) * (η : SL(2, ℝ)) * ((γ⁻¹ : Δ) : SL(2, ℝ))⁻¹,
    conjugate_mem_pieceGroup Δ F₂ F₁ z₂ z₁ γ⁻¹
      (translated_component_inverse Δ F₁ F₂ z₁ z₂ γ hU) η⟩
  left_inv η := by apply Subtype.ext; dsimp only; simp only [Subgroup.coe_inv]; group
  right_inv η := by apply Subtype.ext; dsimp only; simp only [Subgroup.coe_inv]; group
  map_mul' η ξ := by apply Subtype.ext; dsimp only; simp only [Subgroup.coe_mul]; group

end WP.Geometry.HyperbolicModel.FiniteCut.RegionCompletion
