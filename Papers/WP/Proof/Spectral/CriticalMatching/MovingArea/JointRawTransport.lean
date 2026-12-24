import Papers.WP.Proof.Spectral.CriticalMatching.MovingArea.FiniteActualIntegrals
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.MarkedInverse

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.MovingArea
open Set
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.MarkedPantsFamilyProposal
open WP.V5.Stage1.MarkedQuotientTransport
open WP.V5.Stage1.LocalTrialTransport
open scoped UpperHalfPlane MatrixGroups

/-- The joint lift is the original genuine smooth raw state composed with the
normal joint inverse marking; no new trial or error field is supplied. -/
theorem joint_raw_pullback_smooth (Γ : Subgroup SL(2,ℝ))
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) ActualPDE.upperHalfPlaneSet)
    (Ψ : ℝ × ℂ → ℂ) {Ω : Set (ℝ × ℂ)}
    (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ Ω) (hp : ∀ p∈Ω, 0<(Ψ p).im) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u ∘ Ψ) Ω :=
  hu.comp hΨ hp

/-- The joint pullback is the actual raw lift on the entire moving target
quotient open set, as a consequence of the free-word marking. -/
theorem marked_transport_lift {W : Type*} [Group W]
    (ρ₀ ρ₁ : W →* SL(2,ℝ)) [DiscreteTopology ρ₀.range] [DiscreteTopology ρ₁.range]
    (U : Set ℍ) (φ ψ : ℍ → ℍ)
    (hU : ∀ g z, z∈U → ρ₀ g • z∈U)
    (hφ : ∀ g z, z∈U → φ (ρ₀ g • z)=ρ₁ g • φ z)
    (hψ : ∀ z∈φ '' U, ψ z∈U ∧ φ (ψ z)=z)
    (e : (OrbitSurface.projection ρ₀.range '' U) ≃ₜ
      (OrbitSurface.projection ρ₁.range '' (φ '' U)))
    (he : ∀ x : U,(e (imageProjection (OrbitSurface.projection ρ₀.range) U x)).val=
      OrbitSurface.projection ρ₁.range (φ x.val)) (u : ActualPDE.Surface ρ₀.range → ℂ) :
    EqOn (ActualPDE.zeroExtendedLift ρ₁.range (transport e (fun x => u x.val)))
      (ActualPDE.zeroExtendedLift ρ₀.range u ∘ planeExpression ψ)
      (((↑) : ℍ → ℂ) '' (φ '' U)) := by
  have hh := transport_lift_eq ρ₀.range ρ₁.range e u (planeExpression ψ)
    (marked_inverse_cover ρ₀ ρ₁ U φ ψ hU hφ hψ e he)
  rw [lifted_quotient_image (φ '' U) (marked_image_invariant ρ₀ ρ₁ U φ hU hφ)] at hh
  exact hh

/-- A fixed compact source lift controls the entire transported closed support.
This is proved from the actual quotient homeomorphism, not a support field. -/
theorem marked_transport_support {W : Type*} [Group W]
    (ρ₀ ρ₁ : W →* SL(2,ℝ)) [DiscreteTopology ρ₀.range] [DiscreteTopology ρ₁.range]
    (U K : Set ℍ) (hKU : K ⊆ U) (φ : ℍ → ℍ)
    (e : (OrbitSurface.projection ρ₀.range '' U) ≃ₜ
      (OrbitSurface.projection ρ₁.range '' (φ '' U)))
    (he : ∀ x : U,(e (imageProjection (OrbitSurface.projection ρ₀.range) U x)).val=
      OrbitSurface.projection ρ₁.range (φ x.val))
    (u : ActualPDE.Surface ρ₀.range → ℂ) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ OrbitSurface.projection ρ₀.range '' K) :
    tsupport (transport e (fun x => u x.val)) ⊆ OrbitSurface.projection ρ₁.range '' (φ '' K) := by
  have hsU : tsupport u ⊆ OrbitSurface.projection ρ₀.range '' U := hs.trans (image_mono hKU)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := transport_support e (fun x => u x.val) (restrict_compact u hc hsU) hx
  obtain ⟨a,ha,rfl⟩ := hy
  have hau : a.val∈tsupport u := tsupport_comp_subset_preimage u continuous_subtype_val ha
  obtain ⟨z,hz,hez⟩ := hs hau
  have hea : imageProjection (OrbitSurface.projection ρ₀.range) U ⟨z,hKU hz⟩=a := Subtype.ext hez
  refine ⟨φ z,⟨z,hz,rfl⟩,?_⟩
  rw [←hea]
  exact (he ⟨z,hKU hz⟩).symm

/-- A true injective source chart stays injective on the actual target after
marking. Both directions of the original orbit relation are used. -/
theorem marked_chart_injective {W : Type*} [Group W]
    (ρ₀ ρ₁ : W →* SL(2,ℝ)) (U A : Set ℍ) (hAU : A ⊆ U) (φ : ℍ → ℍ)
    (hi : InjOn φ U) (hU : ∀ g z, z∈U → ρ₀ g • z∈U)
    (hφ : ∀ g z, z∈U → φ (ρ₀ g • z)=ρ₁ g • φ z)
    (hq : InjOn (OrbitSurface.projection ρ₀.range) A) :
    InjOn (OrbitSurface.projection ρ₁.range) (φ '' A) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  exact congrArg φ (hq hx hy
    ((marked_projection_fibres ρ₀ ρ₁ U φ hi hU hφ ⟨x,hAU hx⟩ ⟨y,hAU hy⟩).mpr he))

/-- The original fixed Borel chart partition remains disjoint on the actual
target. No independent target partition or parameter-dependent selection occurs. -/
theorem marked_chart_partition_disjoint {W : Type*} [Group W]
    (ρ₀ ρ₁ : W →* SL(2,ℝ)) (U : Set ℍ) (φ : ℍ → ℍ)
    (hi : InjOn φ U) (hU : ∀ g z, z∈U → ρ₀ g • z∈U)
    (hφ : ∀ g z, z∈U → φ (ρ₀ g • z)=ρ₁ g • φ z)
    {m : ℕ} (A : Fin m → Set ℍ) (hAU : ∀ i,A i ⊆ U)
    (hd : Pairwise (fun i j => Disjoint
      (OrbitSurface.projection ρ₀.range '' A i) (OrbitSurface.projection ρ₀.range '' A j))) :
    Pairwise (fun i j => Disjoint
      (OrbitSurface.projection ρ₁.range '' (φ '' A i))
      (OrbitSurface.projection ρ₁.range '' (φ '' A j))) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,he⟩
  have hxy := (marked_projection_fibres ρ₀ ρ₁ U φ hi hU hφ ⟨x,hAU i hx⟩ ⟨y,hAU j hy⟩).mpr he.symm
  exact disjoint_left.mp (hd hij) ⟨x,hx,rfl⟩ ⟨y,hy,hxy.symm⟩

end WP.V5.Stage1.MovingArea
