import Papers.WP.Proof.Local.GenuineCutModuli.NativeOrientedAngularChamberData
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAngularPrimitiveWord
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberPositiveCusp
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsClosedLiftRetwist

/-! The actual angular comparison transports the named physical and
parabolic primitive continuation words, up to their legitimate signs. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology unitInterval

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCusps.DepthTransport
open WP.Topology PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.BoundaryRelabelProposal
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary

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

local notation "p" => restrictedProjection D C
local notation "p'" => restrictedProjection D' C'
local notation "g" j:max => markedEndDeck Δ F hs hd₀ z hz j
local notation "g'" j:max => markedEndDeck Λ F' hs₁ hd₁ z' hz' j
local notation "cuspDepth" => finiteCutCoreDepth Δ F z hz
local notation "cuspDepth'" => finiteCutCoreDepth Λ F' z' hz'

omit hf hf' in
/-- The signed words are read in the same exact covering comparison that
carries both the physical angles and the actual deep cusp radii. -/
theorem native_angular_comparison_transports_signed_end_words
    (β : J ≃ J') (β₀ : B ≃ B') (hβ : ∀ k, β (.inl k) = .inl (β₀ k))
    (ψ : ParabolicCuspClass D ≃ ParabolicCuspClass D')
    (hψ : ∀ i, β (.inr i) = .inr (ψ i))
    (f : X ≃ₜ X') (G : ℍ ≃ₜ ℍ) (E : D ≃* D') (s : B → ℤ)
    (hIso : IsotopicToIdentity G)
    (hProj : ∀ y : C, ρ' (G y.val) = (f (p y)).val)
    (hDeck : ∀ (a : D) y, G (a • y) = E a • G y)
    (hCusp : ∀ c : ParabolicCuspClass D, ∃ R : ℝ, ∀ y : (T).ends (.inr c),
      R ≤ (((T).chart (.inr c)) y).1.val →
      ∃ (hy : y.val ∈ imageDomain D C) (w : (T').ends (β (.inr c))),
        w.val = (f ⟨y.val,hy⟩).val ∧
        (((T').chart (β (.inr c))) w).1 = (((T).chart (.inr c)) y).1)
    (hSign : ∀ k, s k = 1 ∨ s k = -1)
    (hAngle : ∀ (k : B) (t : AddCircle (ell k)), f (χ k t) =
      χ' (β₀ k) (AddCircle.homeomorphAddCircle (ell k) (ell' (β₀ k))
        (physicalPeriod_pos Δ F hs hd₀ z hz k).ne'
        (physicalPeriod_pos Λ F' hs₁ hd₁ z' hz' (β₀ k)).ne' (s k • t))) :
    ∀ j : J, ∃ a : D', E (g j) = a * (g' (β j)) * a⁻¹ ∨
      E (g j) = a * (g' (β j))⁻¹ * a⁻¹ := by
  intro j
  cases j with
  | inl k =>
    rw [hβ]
    let l := β₀ k
    let u (t : ℝ) := retainedPantsPhysicalAxis Δ F z hz hs hd₀ k t
    let v (t : ℝ) := retainedPantsPhysicalAxis Λ F' z' hz' hs₁ hd₁ l t
    let a := markedBoundaryPrimitiveAxis Δ F hs hd₀ z hz k
    let b := markedBoundaryPrimitiveAxis Λ F' hs₁ hd₁ z' hz' l
    have hu (t : ℝ) : (g (.inl k)) • (u t).val = (u (t + ell k)).val := by
      change ((deckEquiv D).symm a.deck) • a.axis t = a.axis (t + a.period)
      have he := deckEquiv_apply D ((deckEquiv D).symm a.deck) (a.axis t)
      rw [(deckEquiv D).apply_symm_apply] at he
      exact he.symm.trans (a.translates t)
    have hv (t : ℝ) : (g' (.inl l)) • (v t).val = (v (t + ell' l)).val := by
      change ((deckEquiv D').symm b.deck) • b.axis t = b.axis (t + b.period)
      have he := deckEquiv_apply D' ((deckEquiv D').symm b.deck) (b.axis t)
      rw [(deckEquiv D').apply_symm_apply] at he
      exact he.symm.trans (b.translates t)
    have hθ (t : ℝ) : ρ' (G (u t).val) =
        ρ' (v (((s k : ℝ) * ((ell' l) / (ell k))) * t + 0)).val := by
      rw [hProj,retainedPantsPhysicalAxis_project,hAngle]
      rw [show (s k • (t : AddCircle (ell k))) =
        (((s k : ℝ) * t : ℝ) : AddCircle (ell k)) by rw [← AddCircle.coe_zsmul,zsmul_eq_mul]]
      rw [AddCircle.homeomorphAddCircle_apply_mk]
      have hp :
          ((s k : ℝ) * t) * ((ell k)⁻¹ * ell' l) = (s k : ℝ) * (ell' l / ell k) * t + 0 := by
        rw [div_eq_mul_inv]
        ring
      rw [hp]
      exact congrArg Subtype.val (retainedPantsPhysicalAxis_project Λ F' z' hz' hs₁ hd₁ l _).symm
    exact original_signed_primitive_of_angular_projection D D'
      (fun t => (u t).val) (fun t => (v t).val)
      a.isometry.continuous b.isometry.continuous G E (g (.inl k)) (g' (.inl l))
      (ell k) (ell' l) 0 (physicalPeriod_pos Δ F hs hd₀ z hz k) (s k) (hSign k) hDeck hu hv hθ
  | inr i =>
    rw [hψ]
    let l := ψ i
    let H := originalSLOrbitHomeomorph D D' G E hDeck
    have hLift (y : ℍ) : ρ' (G y) = H (ρ y) :=
      (originalSLOrbitHomeomorph_projection D D' G E hDeck y).symm
    have hBody (y : X) : H y.val = (f y).val := by
      obtain ⟨z₀,hz₀,hzY⟩ := y.property
      have hEq : p ⟨z₀,hz₀⟩ = y := Subtype.ext hzY
      rw [← hzY,← hLift,hProj ⟨z₀,hz₀⟩,hEq]
    obtain ⟨R,hR⟩ := hCusp i
    let a := finiteCutCoreDepth_pos Δ F z hz
    let a₀ := finiteCutCoreDepth_lt_quarter Δ F z hz
    let b := finiteCutCoreDepth_pos Λ F' z' hz'
    let b₀ := finiteCutCoreDepth_lt_quarter Λ F' z' hz'
    have hRadius (y : (actualClosedCuspCylinders D cuspDepth a a₀).ends i)
        (hy : max R 0 ≤ (((actualClosedCuspCylinders D cuspDepth a a₀).chart i) y).1.val) :
        ∃ w : (actualClosedCuspCylinders D' cuspDepth' b b₀).ends l,
          w.val = H y.val ∧
          (((actualClosedCuspCylinders D' cuspDepth' b b₀).chart l) w).1 =
            (((actualClosedCuspCylinders D cuspDepth a a₀).chart i) y).1 := by
      have hY := hR y ((le_max_left _ _).trans hy)
      rw [hψ i] at hY
      obtain ⟨hyC,w,hw,hW⟩ := hY
      exact ⟨w,hw.trans (hBody ⟨y.val,hyC⟩).symm,hW⟩
    obtain ⟨d,hd | hd⟩ := original_cusp_primitive_deck_orientation D D' cuspDepth a a₀ i
      cuspDepth' b b₀ l H G E hIso hLift hDeck (max R 0) (le_max_right _ _) hRadius
    · exact ⟨d,Or.inl hd.1⟩
    · exact ⟨d,Or.inr hd.1⟩

end WP.V5.Local.MarkedReference
