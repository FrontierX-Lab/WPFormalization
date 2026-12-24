import Papers.WP.Proof.Local.GenuineCutModuli.NativeOrientedAngularChamberComparison

/-! The complete geometric data carried by a native oriented angular comparison. -/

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

/-- The exact geometric data of a signed angular comparison, including
its ambient oriented covering germ and deep actual cusp transport. -/
def NativeOrientedAngularChamberData (β : J ≃ J') (β₀ : B ≃ B') : Prop :=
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
          (physicalPeriod_pos Λ F' hs₁ hd₁ z' hz' (β₀ k)).ne' (s k • t))

include hΓ hd hdF in
theorem exists_native_oriented_angular_data {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n) (Q' : PairModel K' M' g n)
    (hValid : 1 ≤ g ∨ 1 ≤ n)
    (β : J ≃ J') (hβ : β '' U = U') (β₀ : B ≃ B')
    (hβ₀ : ∀ k, β (.inl k) = .inl (β₀ k)) :
    NativeOrientedAngularChamberData Δ F hs hd₀ z hz Λ F' hs₁ hd₁ z' hz' β β₀ :=
  exists_native_oriented_angular_chamber_comparison Γ hΓ d hd hdF Δ F hs hd₀ z hz hf
    Λ F' hs₁ hd₁ z' hz' hf' P Q Q' hValid β hβ β₀ hβ₀


/-- The oriented angular comparison with exact deep cusp radial data. -/
def NativeOrientedAngularChamberRadiusData (β : J ≃ J') (β₀ : B ≃ B') : Prop :=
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
          (physicalPeriod_pos Λ F' hs₁ hd₁ z' hz' (β₀ k)).ne' (s k • t))

include hΓ hd hdF in
theorem exists_native_oriented_angular_data_preserves_deep_radius {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n) (Q' : PairModel K' M' g n)
    (hValid : 1 ≤ g ∨ 1 ≤ n)
    (β : J ≃ J') (hβ : β '' U = U') (β₀ : B ≃ B')
    (hβ₀ : ∀ k, β (.inl k) = .inl (β₀ k)) :
    NativeOrientedAngularChamberRadiusData Δ F hs hd₀ z hz Λ F' hs₁ hd₁ z' hz' β β₀ :=
  exists_native_oriented_angular_chamber_comparison_preserves_deep_radius Γ hΓ d hd hdF Δ F hs hd₀ z hz hf
    Λ F' hs₁ hd₁ z' hz' hf' P Q Q' hValid β hβ β₀ hβ₀


/-- At an actual cusp the radial data imply the original marked tail transport. -/
theorem NativeOrientedAngularChamberRadiusData.forgetRadius
    (β : J ≃ J') (β₀ : B ≃ B')
    (h : NativeOrientedAngularChamberRadiusData Δ F hs hd₀ z hz Λ F' hs₁ hd₁ z' hz' β β₀) :
    NativeOrientedAngularChamberData Δ F hs hd₀ z hz Λ F' hs₁ hd₁ z' hz' β β₀ := by
  obtain ⟨f,G,E,s,a,x,hIso,hx,hGerm,hMap,hProj,hDeck,hCusp,hS,hAngle⟩ := h
  refine ⟨f,G,E,s,a,x,hIso,hx,hGerm,hMap,hProj,hDeck,?_,hS,hAngle⟩
  intro c
  obtain ⟨R,hR⟩ := hCusp c
  refine ⟨R,fun p hp => ?_⟩
  obtain ⟨hP,q,hq,_⟩ := hR p hp
  exact ⟨hP,hq ▸ q.property⟩

end WP.V5.Local.MarkedReference
