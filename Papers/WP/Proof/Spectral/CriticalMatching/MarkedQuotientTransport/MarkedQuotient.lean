import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.QuotientRange
import Papers.WP.Proof.Spectral.ActualQuotientPDE

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.MarkedQuotientTransport
open Set
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups

/-- Saturation is proved from the original orbit relation, not postulated for
the quotient image. -/
theorem projection_preimage_image (Γ : Subgroup SL(2,ℝ)) (U : Set ℍ)
    (hU : ∀ (a : Γ) z, z∈U → a • z∈U) :
    OrbitSurface.projection Γ ⁻¹' (OrbitSurface.projection Γ '' U)=U := by
  ext z
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ w z).mp he
    exact ha ▸ hU a w hw
  · intro hz
    exact ⟨z,hz,rfl⟩

theorem marked_image_invariant {W : Type*} [Group W]
    (ρ₀ ρ₁ : W →* SL(2,ℝ)) (U : Set ℍ) (φ : ℍ → ℍ)
    (hU : ∀ g z, z∈U → ρ₀ g • z∈U)
    (hφ : ∀ g z, z∈U → φ (ρ₀ g • z)=ρ₁ g • φ z) :
    ∀ (a : ρ₁.range) z, z∈φ '' U → a • z∈φ '' U := by
  rintro a z ⟨x,hx,rfl⟩
  obtain ⟨g,hg⟩ := a.property
  refine ⟨ρ₀ g • x,hU g x hx,?_⟩
  change φ (ρ₀ g • x)=(a:SL(2,ℝ)) • φ x
  rw [hφ g x hx,hg]

theorem marked_projection_fibres {W : Type*} [Group W]
    (ρ₀ ρ₁ : W →* SL(2,ℝ)) (U : Set ℍ) (φ : ℍ → ℍ)
    (hi : Set.InjOn φ U)
    (hU : ∀ g z, z∈U → ρ₀ g • z∈U)
    (hφ : ∀ g z, z∈U → φ (ρ₀ g • z)=ρ₁ g • φ z) :
    ∀ x y : U,
      OrbitSurface.projection ρ₀.range x.val=OrbitSurface.projection ρ₀.range y.val ↔
      OrbitSurface.projection ρ₁.range (φ x.val)=OrbitSurface.projection ρ₁.range (φ y.val) := by
  intro x y
  constructor
  · intro he
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff ρ₀.range x.val y.val).mp he
    obtain ⟨g,hg⟩ := a.property
    apply (OrbitSurface.projection_eq_iff ρ₁.range _ _).mpr
    refine ⟨⟨ρ₁ g,⟨g,rfl⟩⟩,?_⟩
    change ρ₁ g • φ x.val=φ y.val
    rw [←hφ g x.val x.property,hg]
    exact congrArg φ ha
  · intro he
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff ρ₁.range _ _).mp he
    obtain ⟨g,hg⟩ := a.property
    apply (OrbitSurface.projection_eq_iff ρ₀.range _ _).mpr
    refine ⟨⟨ρ₀ g,⟨g,rfl⟩⟩,?_⟩
    apply hi (hU g x.val x.property) y.property
    rw [hφ g x.val x.property,hg]
    exact ha

/-- An actual free-word marking descends to the two literal quotient images.
The fibre equivalence, image saturation and quotient homeomorphism are all
proved; none of them is an input field. -/
theorem marked_quotient_homeomorph {W : Type*} [Group W]
    (ρ₀ ρ₁ : W →* SL(2,ℝ)) (U : Set ℍ) (hUo : IsOpen U) (φ : ℍ → ℍ)
    (ho : Topology.IsOpenEmbedding (fun z : U => φ z.val))
    (hU : ∀ g z, z∈U → ρ₀ g • z∈U)
    (hφ : ∀ g z, z∈U → φ (ρ₀ g • z)=ρ₁ g • φ z) :
    IsOpen (OrbitSurface.projection ρ₀.range '' U) ∧
    IsOpen (OrbitSurface.projection ρ₁.range '' (φ '' U)) ∧
    ∃ e : (OrbitSurface.projection ρ₀.range '' U) ≃ₜ
        (OrbitSurface.projection ρ₁.range '' (φ '' U)),
      ∀ x : U,
        (e (imageProjection (OrbitSurface.projection ρ₀.range) U x)).val =
          OrbitSurface.projection ρ₁.range (φ x.val) := by
  have hi : Set.InjOn φ U := by
    intro x hx y hy he
    exact congrArg Subtype.val (ho.injective (show (fun z : U => φ z.val) ⟨x,hx⟩ =
      (fun z : U => φ z.val) ⟨y,hy⟩ from he))
  have hopen : IsOpen (φ '' U) := by
    have he : (fun z : U => φ z.val) '' Set.univ=φ '' U := by
      ext z
      simp only [mem_image,mem_univ,true_and,Subtype.exists,exists_prop]
    rw [←he]
    exact ho.isOpenMap _ isOpen_univ
  refine ⟨(OrbitSurface.isOpenQuotientMap_projection ρ₀.range).isOpenMap U hUo,
    (OrbitSurface.isOpenQuotientMap_projection ρ₁.range).isOpenMap _ hopen,?_⟩
  exact quotient_image_homeomorph _ _
    (OrbitSurface.isOpenQuotientMap_projection ρ₀.range)
    (OrbitSurface.isOpenQuotientMap_projection ρ₁.range) U hUo φ ho
    (marked_projection_fibres ρ₀ ρ₁ U φ hi hU hφ)

end WP.V5.Stage1.MarkedQuotientTransport
