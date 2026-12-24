import Papers.WP.Proof.Local.GenuineCutModuli.NativeOrientedChamberComparison
import Papers.WP.Proof.Topology.ClosedCylinderEndNeighborhoods

/-! The oriented exact labelled comparison can carry every true primitive
boundary parameter by its signed physical period rescaling. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Filter Metric Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology unitInterval

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCusps.DepthTransport WP.Topology PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.Representation WP.V5.Local.FN
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hΓ : OrbitSurface.area Γ univ ≠ ⊤) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut)
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd₀ : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (F' : Finset (Classes.Primitive Λ))
  (hs₁ : ∀ c ∈ F', InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ c).axis)
    (Ico 0 (Classes.length Λ c)))
  (hd₁ : ∀ c ∈ F', ∀ d ∈ F', c ≠ d → Disjoint (Classes.trace Λ c) (Classes.trace Λ d))
  (z' : ℍ) (hz' : z' ∈ cutOpen Λ F') (hf' : OrbitSurface.area Λ univ ≠ ⊤)

local notation "K₀" => deepParabolicTruncation Γ d
local notation "M₀" => coreBoundary Γ d
local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "K" => finiteCutCompactCore Δ F z hz
local notation "M" => markedCoreBoundary Δ F hs hd₀ z hz hf
local notation "J" => markedIndex Δ F z
local notation "T" => actualTargetClosedCylinderEnds Δ F hs hd₀ z hz
local notation "U" => range (Sum.inr : ParabolicCuspClass D → J)
local notation "ρ" => OrbitSurface.projection D
local notation "D'" => pieceGroup Λ F' z'
local notation "C'" => pieceDomain Λ F' z'
local notation "K'" => finiteCutCompactCore Λ F' z' hz'
local notation "M'" => markedCoreBoundary Λ F' hs₁ hd₁ z' hz' hf'
local notation "J'" => markedIndex Λ F' z'
local notation "T'" => actualTargetClosedCylinderEnds Λ F' hs₁ hd₁ z' hz'
local notation "U'" => range (Sum.inr : ParabolicCuspClass D' → J')
local notation "ρ'" => OrbitSurface.projection D'
local notation "X" => Space D C
local notation "X'" => Space D' C'
local notation "B" => ConnectedComponents (boundary D C)
local notation "B'" => ConnectedComponents (boundary D' C')
local notation "ell" => physicalPeriod Δ F hs hd₀ z hz
local notation "ell'" => physicalPeriod Λ F' hs₁ hd₁ z' hz'
local notation "χ" => (fun k : B => fun t : AddCircle (ell k) =>
  (physicalCircle Δ F hs hd₀ z hz k t).val.val)
local notation "χ'" => (fun k : B' => fun t : AddCircle (ell' k) =>
  (physicalCircle Λ F' hs₁ hd₁ z' hz' k t).val.val)

include hΓ hd hdF in
/-- Arbitrarily marked actual native closed chambers of the same type
admit a signed physical angular comparison, with an oriented original
equivariant lift and a common Möbius germ through their true interiors. -/
theorem exists_native_oriented_angular_chamber_comparison_preserves_deep_radius {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n) (Q' : PairModel K' M' g n)
    (hValid : 1 ≤ g ∨ 1 ≤ n)
    (β : J ≃ J') (hβ : β '' U = U') (β₀ : B ≃ B')
    (hβ₀ : ∀ k, β (.inl k) = .inl (β₀ k)) :
    ∃ (f : X ≃ₜ X') (G : ℍ ≃ₜ ℍ) (E : D ≃* D') (s : B → ℤ)
      (a : PSL2) (x : ℍ),
      IsotopicToIdentity G ∧ x ∈ cutComponent Δ F z ∧
      (∀ᶠ y in 𝓝 x, G y = a • y) ∧
      MapsTo G (cutComponent Δ F z) (cutComponent Λ F' z') ∧
      (∀ p : C, ρ' (G p.val) = (f (restrictedProjection D C p)).val) ∧
      (∀ (a : D) y, G (a • y) = E a • G y) ∧
      (∀ c : ParabolicCuspClass D, ∃ R : ℝ, ∀ p : (T).ends (.inr c),
        R ≤ (((T).chart (.inr c)) p).1.val →
        ∃ (hp : p.val ∈ imageDomain D C) (q : (T').ends (β (.inr c))),
          q.val = (f ⟨p.val,hp⟩).val ∧
          (((T').chart (β (.inr c))) q).1 = (((T).chart (.inr c)) p).1) ∧
      (∀ k, s k = 1 ∨ s k = -1) ∧
      ∀ (k : B) (t : AddCircle (ell k)), f (χ k t) =
        χ' (β₀ k) (AddCircle.homeomorphAddCircle (ell k) (ell' (β₀ k))
          (physicalPeriod_pos Δ F hs hd₀ z hz k).ne'
          (physicalPeriod_pos Λ F' hs₁ hd₁ z' hz' (β₀ k)).ne' (s k • t)) := by
  obtain ⟨H,G,a,x,hEnds,hRadius,hBody,hIso,hx,hGerm,hProj⟩ :=
    exists_native_oriented_labelled_chamber_comparison_preserves_radius Γ hΓ d hd hdF
      Δ F hs hd₀ z hz hf Λ F' hs₁ hd₁ z' hz' hf' P Q Q' hValid β hβ
  have hSub (p : OrbitSurface D) : p ∈ imageDomain D C ↔ H p ∈ imageDomain D' C' := by
    rw [← hBody,H.injective.mem_set_image]
  let f := H.subtype hSub
  have hMatch (k : B) : f '' range (χ k) = range (χ' (β₀ k)) := by
    rw [← native_outward_funnel_attach_eq_physical_circle Δ F hs hd₀ z hz hf,
      ← native_outward_funnel_attach_eq_physical_circle Λ F' hs₁ hd₁ z' hz' hf']
    have hE := hEnds (.inl k)
    rw [hβ₀] at hE
    have hE' (p : X) : p.val ∈ (T).ends (.inl k) ↔
        (f p).val ∈ (T').ends (.inl (β₀ k)) := by
      change p.val ∈ (T).ends (.inl k) ↔ H p.val ∈ (T').ends (.inl (β₀ k))
      rw [← hE,H.injective.mem_set_image]
    change f '' {p : X | p.val ∈ (T).ends (.inl k)} =
      {p : X' | p.val ∈ (T').ends (.inl (β₀ k))}
    rw [show {p : X | p.val ∈ (T).ends (.inl k)} =
      f ⁻¹' {p : X' | p.val ∈ (T').ends (.inl (β₀ k))} from Set.ext hE',
      f.image_preimage]
  obtain ⟨f',s,V,W,hs',hV,hVx,hAgree,hW,hWFix,hAngle⟩ :=
    exists_native_chamber_angular_comparison_with_compact_support
    Δ F hs hd₀ z hz f (fun k => ell' (β₀ k))
    (fun k => physicalPeriod_pos Λ F' hs₁ hd₁ z' hz' _)
    (fun k => χ' (β₀ k)) (fun k => native_physical_boundary_circle_isClosedEmbedding Λ F' hs₁ hd₁ z' hz' _)
    hMatch x hx
  let e (k : B) := AddCircle.homeomorphAddCircle (ell k) (ell' (β₀ k))
    (physicalPeriod_pos Δ F hs hd₀ z hz k).ne'
    (physicalPeriod_pos Λ F' hs₁ hd₁ z' hz' (β₀ k)).ne'
  have hMatch' (k : B) : f' '' range (χ k) = range (χ' (β₀ k)) := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨e k (s k • t),(hAngle k t).symm⟩
    · rintro _ ⟨t,rfl⟩
      obtain ⟨v,rfl⟩ := (e k).surjective t
      have hS : Involutive (fun p : AddCircle (ell k) => s k • p) := by
        rcases hs' k with h | h <;> intro p <;> simp [h]
      have hSv : s k • (s k • v) = v := hS v
      exact ⟨χ k (s k • v),⟨_,rfl⟩,by rw [hAngle,hSv]⟩
  obtain ⟨H',hCore,_,hBody'⟩ := native_completed_chambers_homeomorph_of_closed_cuffs
    Δ F hs hd₀ z hz hf Λ F' hs₁ hd₁ z' hz' hf' β₀ f' hMatch'
  obtain ⟨O,hO,hOV⟩ := isOpen_induced_iff.mp hV
  have hxO : ρ x ∈ O := by
    let p : X := ⟨ρ x,⟨x,subset_closure hx,rfl⟩⟩
    change p ∈ Subtype.val ⁻¹' O
    rw [hOV]
    exact hVx
  have hLocal : ∀ᶠ y in 𝓝 x, ρ' (a • y) = H' (ρ y) := by
    filter_upwards [hGerm,(cutComponent_open Δ F z).mem_nhds hx,
      (hO.preimage (OrbitSurface.continuous_projection D)).mem_nhds hxO] with y hyA hy hyO
    let p : X := ⟨ρ y,⟨y,subset_closure hy,rfl⟩⟩
    have hpV : p ∈ V := by
      rw [← hOV]
      exact hyO
    have h1 := hCore p
    change H' (ρ y) = (f' p).val at h1
    rw [h1,hAgree hpV]
    rw [← hyA,hProj y]
    rfl
  obtain ⟨G',E,hIso',hgerm,hProj',hDeck⟩ :=
    original_oriented_SL_quotient_lift_of_mobius_germ D D' H' a x hLocal
  refine ⟨f',G',E,s,a,x,hIso',hx,hgerm,?_,?_,hDeck,?_,hs',hAngle⟩
  · intro y hy
    have hy' : ρ y ∈ interior (imageDomain D C) := by
      change y ∈ ρ ⁻¹' interior (imageDomain D C)
      rw [preimage_interior D C (pieceDomain_invariant Δ F z),pieceDomain_interior_eq_component Δ F z hz]
      exact hy
    have hG' : ρ' (G' y) ∈ interior (imageDomain D' C') := by
      rw [hProj',← hBody',← H'.image_interior]
      exact mem_image_of_mem _ hy'
    rw [← pieceDomain_interior_eq_component Λ F' z' hz',
      ← preimage_interior D' C' (pieceDomain_invariant Λ F' z')]
    exact hG'
  · intro p
    rw [hProj',show ρ p.val = (restrictedProjection D C p).val from rfl,hCore]
  · intro c
    obtain ⟨R,hR⟩ := (T).eventually_avoids_compact (.inr c) (Subtype.val '' W)
      (hW.image continuous_subtype_val)
    refine ⟨R,fun p hp => ?_⟩
    have hPC : p.val ∈ imageDomain D C := by
      apply interior_subset
      have hmono := classRegion_mono D (finiteCutCoreDepth Δ F z hz)
        (finiteCutDepthSupport Δ F z hz) (finiteCutDepthSupport_bounds Δ F z hz).2.1.le c
      exact (closure_mono hmono).trans ((finiteCut_depth_support_inside Δ F z hz c).trans
        (componentOrbitImage_eq_domain_interior Δ F z hz).subset) p.property
    obtain ⟨q,hq,hr⟩ := hRadius (.inr c) p
    refine ⟨hPC,q,?_,hr⟩
    have hpW : (⟨p.val,hPC⟩ : X) ∈ Wᶜ := fun h => hR p hp ⟨_,h,rfl⟩
    rw [hWFix hpW]
    exact hq

include hΓ hd hdF in
/-- The oriented native angular data retaining the prescribed exact cusp tails. -/
theorem exists_native_oriented_angular_chamber_comparison {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n) (Q' : PairModel K' M' g n)
    (hValid : 1 ≤ g ∨ 1 ≤ n)
    (β : J ≃ J') (hβ : β '' U = U') (β₀ : B ≃ B')
    (hβ₀ : ∀ k, β (.inl k) = .inl (β₀ k)) :
    ∃ (f : X ≃ₜ X') (G : ℍ ≃ₜ ℍ) (E : D ≃* D') (s : B → ℤ)
      (a : PSL2) (x : ℍ),
      IsotopicToIdentity G ∧ x ∈ cutComponent Δ F z ∧
      (∀ᶠ y in 𝓝 x, G y = a • y) ∧
      MapsTo G (cutComponent Δ F z) (cutComponent Λ F' z') ∧
      (∀ p : C, ρ' (G p.val) = (f (restrictedProjection D C p)).val) ∧
      (∀ (a : D) y, G (a • y) = E a • G y) ∧
      (∀ c : ParabolicCuspClass D, ∃ R : ℝ, ∀ p : (T).ends (.inr c),
        R ≤ (((T).chart (.inr c)) p).1.val →
        ∃ hp : p.val ∈ imageDomain D C, (f ⟨p.val,hp⟩).val ∈ (T').ends (β (.inr c))) ∧
      (∀ k, s k = 1 ∨ s k = -1) ∧
      ∀ (k : B) (t : AddCircle (ell k)), f (χ k t) =
        χ' (β₀ k) (AddCircle.homeomorphAddCircle (ell k) (ell' (β₀ k))
          (physicalPeriod_pos Δ F hs hd₀ z hz k).ne'
          (physicalPeriod_pos Λ F' hs₁ hd₁ z' hz' (β₀ k)).ne' (s k • t)) := by
  obtain ⟨f,G,E,s,a,x,hIso,hx,hGerm,hMap,hProj,hDeck,hCusp,hS,hAngle⟩ :=
    exists_native_oriented_angular_chamber_comparison_preserves_deep_radius Γ hΓ d hd hdF
      Δ F hs hd₀ z hz hf Λ F' hs₁ hd₁ z' hz' hf' P Q Q' hValid β hβ β₀ hβ₀
  refine ⟨f,G,E,s,a,x,hIso,hx,hGerm,hMap,hProj,hDeck,?_,hS,hAngle⟩
  intro c
  obtain ⟨R,hR⟩ := hCusp c
  refine ⟨R,fun p hp => ?_⟩
  obtain ⟨hP,q,hq,_⟩ := hR p hp
  exact ⟨hP,hq ▸ q.property⟩

end WP.V5.Local.MarkedReference
