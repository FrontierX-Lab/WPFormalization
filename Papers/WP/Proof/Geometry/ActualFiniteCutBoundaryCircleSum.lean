import Papers.WP.Proof.Geometry.ActualFiniteCutEvenCompleteTopology
import Papers.WP.Proof.Geometry.PrimitiveStandardCollars
import Papers.WP.Proof.Geometry.ActualSimpleCollarEmbedding
import Papers.WP.Proof.Geometry.HyperbolicCyclicQuotient

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge Axial FreeLoops
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "K" => ConnectedComponents B
local notation "i" => boundaryComponentLift Δ F hs hd z hz
def finiteCutBoundaryFrame (k : K) : SL(2, ℝ) :=
  liftFrame Δ (i k).val.1.val (i k).val.2

local notation "P" => finiteCutBoundaryFrame Δ F hs hd z hz
local notation "T" => (fun k : K => boundaryLineTrace Γ C
  (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) (P k))

/-- The original actual least period belonging to a genuine physical component. -/
def finiteCutBoundaryPeriod (k : K) : ℝ := Classes.length Δ (i k).val.1.val

/-- An actual homeomorphism, chosen only from the proved original period/fiber theorem. -/
def finiteCutBoundaryCircle (k : K) : AddCircle (finiteCutBoundaryPeriod Δ F hs hd z hz k) ≃ₜ
    T k :=
  Classical.choose (cutLift_boundary_circle_homeomorph Δ F hs hd z hz
    (i k).val.1.val (i k).val.1.property (i k).val.2 (i k).property)

theorem finiteCutBoundaryCircle_parameter (k : K) (t : ℝ) :
    (finiteCutBoundaryCircle Δ F hs hd z hz k
      (t : AddCircle (finiteCutBoundaryPeriod Δ F hs hd z hz k))).val.val.val =
    OrbitSurface.projection Γ (cutLiftAxis Δ (i k).val.1.val (i k).val.2 t) :=
  Classical.choose_spec (cutLift_boundary_circle_homeomorph Δ F hs hd z hz
    (i k).val.1.val (i k).val.1.property (i k).val.2 (i k).property) t

theorem finiteCutBoundaryPeriod_pos (k : K) : 0 < finiteCutBoundaryPeriod Δ F hs hd z hz k :=
  (Classes.representative Δ (i k).val.1.val).period_pos

/-- The chosen trace is EXACTLY its original component fiber, including every point. -/
theorem finiteCutBoundaryTrace_component (k : K) :
    T k = {b : B | ConnectedComponents.mk b = k} := by
  have hP : range (conjugateAxis (P k)) ⊆ frontier C := by
    dsimp only [finiteCutBoundaryFrame]
    rw [← axisLift_eq_normalized]
    exact (i k).property
  change boundaryLineTrace Γ C (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) (P k) = _
  rw [boundaryLineTrace_eq_component Γ C (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    (P k) hP (boundaryCutLiftPoint Δ F z (i k))
    (boundaryCutLiftPoint_mem_trace Δ F z (i k))]
  ext b
  rw [← ConnectedComponents.coe_eq_coe']
  change ConnectedComponents.mk b = boundaryCutLiftComponent Δ F z (i k) ↔ _
  rw [boundaryComponentLift_spec Δ F hs hd z hz k]
  rfl

/-- All actual components are clopen in B, without compactness of the whole Q. -/
theorem finiteCutBoundaryTrace_clopen (k : K) : IsClopen (T k) := by
  apply boundaryLineTrace_isClopen Γ C (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
  dsimp only [finiteCutBoundaryFrame]
  rw [← axisLift_eq_normalized]
  exact (i k).property

/-- The genuine full finite circle family, not a list of separately existing circles. -/
def finiteCutBoundaryCircleSumMap :
    (Σ k : K, AddCircle (finiteCutBoundaryPeriod Δ F hs hd z hz k)) → B :=
  fun p => (finiteCutBoundaryCircle Δ F hs hd z hz p.1 p.2).val

theorem finiteCutBoundaryCircleSumMap_component
    (p : Σ k : K, AddCircle (finiteCutBoundaryPeriod Δ F hs hd z hz k)) :
    ConnectedComponents.mk (finiteCutBoundaryCircleSumMap Δ F hs hd z hz p) = p.1 := by
  have hp := (finiteCutBoundaryCircle Δ F hs hd z hz p.1 p.2).property
  exact (Set.ext_iff.mp (finiteCutBoundaryTrace_component Δ F hs hd z hz p.1) _).mp hp

theorem finiteCutBoundaryCircleSumMap_bijective :
    Function.Bijective (finiteCutBoundaryCircleSumMap Δ F hs hd z hz) := by
  constructor
  · rintro ⟨k, x⟩ ⟨l, y⟩ he
    have hk : k = l := by
      calc
        k = ConnectedComponents.mk (finiteCutBoundaryCircleSumMap Δ F hs hd z hz ⟨k, x⟩) :=
          (finiteCutBoundaryCircleSumMap_component Δ F hs hd z hz ⟨k, x⟩).symm
        _ = ConnectedComponents.mk (finiteCutBoundaryCircleSumMap Δ F hs hd z hz ⟨l, y⟩) :=
          congrArg ConnectedComponents.mk he
        _ = l := finiteCutBoundaryCircleSumMap_component Δ F hs hd z hz ⟨l, y⟩
    subst l
    have hxy : x = y := (finiteCutBoundaryCircle Δ F hs hd z hz k).injective (Subtype.ext he)
    exact congrArg (Sigma.mk k) hxy
  · intro b
    let k : K := ConnectedComponents.mk b
    have hb : b ∈ T k := by rw [finiteCutBoundaryTrace_component]; rfl
    exact ⟨⟨k, (finiteCutBoundaryCircle Δ F hs hd z hz k).symm ⟨b, hb⟩⟩,
      congrArg Subtype.val ((finiteCutBoundaryCircle Δ F hs hd z hz k).apply_symm_apply ⟨b, hb⟩)⟩

/-- The entire original physical boundary is homeomorphic to the finite sum of actual circles. -/
def finiteCutBoundaryCircleSum :
    (Σ k : K, AddCircle (finiteCutBoundaryPeriod Δ F hs hd z hz k)) ≃ₜ B := by
  refine (Equiv.ofBijective (finiteCutBoundaryCircleSumMap Δ F hs hd z hz)
    (finiteCutBoundaryCircleSumMap_bijective Δ F hs hd z hz)).toHomeomorphOfContinuousOpen ?_ ?_
  · apply continuous_sigma
    intro k
    exact continuous_subtype_val.comp (finiteCutBoundaryCircle Δ F hs hd z hz k).continuous
  · apply isOpenMap_sigma.mpr
    intro k
    exact (finiteCutBoundaryTrace_clopen Δ F hs hd z hz k).isOpen.isOpenMap_subtype_val.comp
      (finiteCutBoundaryCircle Δ F hs hd z hz k).isOpenMap

theorem finiteCutBoundaryCircleSum_forward :
    ⇑(finiteCutBoundaryCircleSum Δ F hs hd z hz) =
      finiteCutBoundaryCircleSumMap Δ F hs hd z hz := rfl

include hs hd hz in
/-- Compactness of B follows from its actual finite clopen circle decomposition. -/
theorem finiteCutBoundary_compact : IsCompact (B : Set (Space Γ C)) := by
  let := finite_cut_boundary_components Δ F hs hd z hz
  let (k : K) : Fact (0 < finiteCutBoundaryPeriod Δ F hs hd z hz k) :=
    ⟨finiteCutBoundaryPeriod_pos Δ F hs hd z hz k⟩
  have : CompactSpace B := (finiteCutBoundaryCircleSum Δ F hs hd z hz).compactSpace
  exact isCompact_iff_compactSpace.mpr this

end WP.Geometry.HyperbolicModel.FiniteCut
