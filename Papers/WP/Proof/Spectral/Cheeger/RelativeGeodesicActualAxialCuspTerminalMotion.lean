import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAxialCuspTerminalBlocks
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualEssentialTerminalMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalWallCarrier

/-! Compose the original axial and cusp endpoints and closed supports
into an actual cumulative essential motion. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ
local notation "X" => Space Γ C

set_option maxHeartbeats 3000000 in
-- All fields track the same original parameter through the two dependent index families.
include hf hs hd hz in
/-- Two actual terminal block families with one original initial motion
supply the exact cumulative motion and supports of their mixed contours. -/
theorem exists_actual_axial_cusp_terminal_motion_of_blocks
    {ι : Type} {ma mc : ℕ} (na : Fin ma → ℕ) (nc : Fin mc → ℕ)
    (idx : ι ≃ ((Σ j : Fin ma, Fin (na j)) ⊕ (Σ j : Fin mc, Fin (nc j))))
    (f : ι → ClosedLoop X)
    (a : Fin ma → Classes.Primitive Γ)
    (M : CompactCutIsotopy Γ C)
    (Ax : ∀ j, AxialClassTerminalBlock (fun i => f (idx.symm (Sum.inl ⟨j,i⟩))) (a j))
    (Cusp : ∀ j, CuspClassTerminalBlock (fun i => f (idx.symm (Sum.inr ⟨j,i⟩))))
    (hAx : ∀ j, (Ax j).initialMotion = M) (hCusp : ∀ j, (Cusp j).initialMotion = M)
    (hAxDis : ∀ k, Pairwise (fun j l => Disjoint ((Ax j).region k) ((Ax l).region k)))
    (hCuspDis : ∀ k, Pairwise (fun j l => Disjoint ((Cusp j).region k) ((Cusp l).region k)))
    (hCross : ∀ k j l, Disjoint ((Ax j).region k) ((Cusp l).region k))
    (S : Finset (Classes.Primitive Γ))
    (hS : ∀ b, b ∈ S ↔ (∃ j, a j = b) ∧ ¬ Classes.trace Γ b ⊆ frontier (imageDomain Γ C)) :
    ∃ ignored : Set X, ignored ⊆ boundary Γ C ∧ IsClosed ignored ∧
      Nonempty (ComponentwiseCutTerminalMotion f (⋃ b ∈ S, finiteCutTrace Δ hf F hs hd z hz b) ignored) := by
  classical
  let J := Fin ma ⊕ Fin mc
  let region (j : J) (k : ℕ) : Set (OrbitSurface Γ) :=
    j.elim (fun l => (Ax l).region k) (fun l => (Cusp l).region k)
  let localMotion (k : ℕ) (j : J) : CompactCutIsotopy Γ C :=
    j.elim (fun l => (Ax l).localMotion k) (fun l => (Cusp l).localMotion k)
  have hClosed (j : J) : ∀ k, IsClosed (region j k) := by
    cases j with
    | inl j => exact (Ax j).region_closed
    | inr j => exact (Cusp j).region_closed
  have hAnti (j : J) : Antitone (region j) := by
    cases j with
    | inl j => exact (Ax j).region_antitone
    | inr j => exact (Cusp j).region_antitone
  have hFixed (k : ℕ) (j : J) : ∀ t x, x ∉ region j k → (localMotion k j).map t x = x := by
    cases j with
    | inl j => exact (Ax j).local_fixed k
    | inr j => exact (Cusp j).local_fixed k
  have hRegionDis (k : ℕ) : (univ : Set J).PairwiseDisjoint (fun j => region j k) := by
    intro j _ l _ hjl
    cases j with
    | inl j =>
      cases l with
      | inl l => exact hAxDis k (fun h => hjl (congrArg Sum.inl h))
      | inr l => exact hCross k j l
    | inr j =>
      cases l with
      | inl l => exact (hCross k l j).symm
      | inr l => exact hCuspDis k (fun h => hjl (congrArg Sum.inr h))
  let ignoredPart (j : Fin ma) : Set X :=
    if Classes.trace Γ (a j) ⊆ frontier (imageDomain Γ C)
    then Subtype.val ⁻¹' Classes.trace Γ (a j) else ∅
  let ignored : Set X := ⋃ j, ignoredPart j
  have hTrace (j : Fin ma) :
      (Subtype.val ⁻¹' Classes.trace Γ (a j) : Set X) = finiteCutTrace Δ hf F hs hd z hz (a j) := by
    let wall : Set X := finiteCutTrace Δ hf F hs hd z hz (a j)
    have he : (Subtype.val '' wall : Set (OrbitSurface Γ)) = Classes.trace Γ (a j) :=
      finiteCutTrace_values Δ hf F hs hd z hz (a j)
    change _ = wall
    rw [← he]
    exact Set.preimage_image_eq wall Subtype.val_injective
  have hLimitAx (j : Fin ma) :
      (⋂ k, Subtype.val ⁻¹' region (Sum.inl j) k : Set X) =
        Subtype.val ⁻¹' Classes.trace Γ (a j) := by
    rw [← preimage_iInter]
    exact congrArg (fun T : Set (OrbitSurface Γ) => Subtype.val ⁻¹' T) (Ax j).region_limit
  have hLimitCusp (j : Fin mc) :
      (⋂ k, Subtype.val ⁻¹' region (Sum.inr j) k : Set X) = ∅ := by
    rw [← preimage_iInter]
    change (Subtype.val ⁻¹' ⋂ k, (Cusp j).region k : Set X) = ∅
    rw [(Cusp j).region_limit, preimage_empty]
  have hLimit :
      (⋃ j, ⋂ k, Subtype.val ⁻¹' region j k : Set X) =
        (⋃ b ∈ S, finiteCutTrace Δ hf F hs hd z hz b) ∪ ignored := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      cases j with
      | inl j =>
        rw [hLimitAx] at hj
        by_cases h : Classes.trace Γ (a j) ⊆ frontier (imageDomain Γ C)
        · apply Or.inr (mem_iUnion.mpr ⟨j, ?_⟩)
          change x ∈ ignoredPart j
          dsimp only [ignoredPart]
          rw [ite_eq_left h]
          exact hj
        · exact Or.inl (mem_iUnion₂.mpr ⟨a j,(hS (a j)).mpr ⟨⟨j,rfl⟩,h⟩,hTrace j ▸ hj⟩)
      | inr j =>
        rw [hLimitCusp] at hj
        exact ((notMem_empty x) hj).elim
    · rintro (hx | hx)
      · obtain ⟨b,hb,hx⟩ := mem_iUnion₂.mp hx
        obtain ⟨⟨j,rfl⟩,_⟩ := (hS b).mp hb
        exact mem_iUnion.mpr ⟨Sum.inl j, (hLimitAx j).symm ▸ ((hTrace j).symm ▸ hx)⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        change x ∈ ignoredPart j at hj
        by_cases h : Classes.trace Γ (a j) ⊆ frontier (imageDomain Γ C)
        · dsimp only [ignoredPart] at hj
          rw [ite_eq_left h] at hj
          exact mem_iUnion.mpr ⟨Sum.inl j, (hLimitAx j).symm ▸ hj⟩
        · dsimp only [ignoredPart] at hj
          rw [ite_eq_right h] at hj
          exact ((notMem_empty x) hj).elim
  have hIgnored : ignored ⊆ boundary Γ C ∪ ∅ := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    change x ∈ ignoredPart j at hj
    by_cases h : Classes.trace Γ (a j) ⊆ frontier (imageDomain Γ C)
    · dsimp only [ignoredPart] at hj
      rw [ite_eq_left h] at hj
      exact Or.inl (h hj)
    · dsimp only [ignoredPart] at hj
      rw [ite_eq_right h] at hj
      exact ((notMem_empty x) hj).elim
  have hIgnoredClosed : IsClosed ignored := isClosed_iUnion_of_finite fun j => by
    by_cases h : Classes.trace Γ (a j) ⊆ frontier (imageDomain Γ C)
    · dsimp only [ignoredPart]
      rw [ite_eq_left h, ← (Ax j).region_limit]
      exact (isClosed_iInter (Ax j).region_closed).preimage continuous_subtype_val
    · dsimp only [ignoredPart]
      rw [ite_eq_right h]
      exact isClosed_empty
  let part (i : ι) : J := (idx i).elim (fun p => Sum.inl p.1) (fun p => Sum.inr p.1)
  let tr (i : ι) := (idx i).elim
    (fun p => (Ax p.1).trace p.2) (fun p => (Cusp p.1).trace p.2)
  let frame (i : ι) := (idx i).elim
    (fun p => (Ax p.1).frame p.2) (fun p => (Cusp p.1).frame p.2)
  let deck (i : ι) := (idx i).elim
    (fun p => (Ax p.1).deck p.2) (fun p => (Cusp p.1).deck p.2)
  let terminal (k : ℕ) (i : ι) := (idx i).elim
    (fun p => (Ax p.1).terminal k p.2) (fun p => (Cusp p.1).terminal k p.2)
  refine ⟨ignored, (by simpa only [union_empty] using hIgnored), hIgnoredClosed, ?_⟩
  refine ⟨componentwiseCutTerminalMotion_of_separated f
    (⋃ b ∈ S, finiteCutTrace Δ hf F hs hd z hz b) ignored M localMotion region part
      hClosed hAnti hRegionDis hFixed hLimit tr frame deck ?_ ?_ terminal ?_ ?_ ?_ ?_⟩
  · intro i
    cases h : idx i with
    | inl p => simpa only [tr,frame,deck,h,Sum.elim_inl] using (Ax p.1).deck_point p.2
    | inr p => simpa only [tr,frame,deck,h,Sum.elim_inr] using (Cusp p.1).deck_point p.2
  · intro i t
    cases h : idx i with
    | inl p =>
      have he : idx.symm (Sum.inl p) = i := (congrArg idx.symm h).symm.trans (idx.symm_apply_apply i)
      simpa only [tr,frame,h,he,Sum.elim_inl] using (Ax p.1).initial_projection p.2 t
    | inr p =>
      have he : idx.symm (Sum.inr p) = i := (congrArg idx.symm h).symm.trans (idx.symm_apply_apply i)
      simpa only [tr,frame,h,he,Sum.elim_inr] using (Cusp p.1).initial_projection p.2 t
  · intro k i
    cases h : idx i with
    | inl p => simpa only [tr,terminal,h,Sum.elim_inl] using (Ax p.1).terminal_model k p.2
    | inr p => simpa only [tr,terminal,h,Sum.elim_inr] using (Cusp p.1).terminal_model k p.2
  · intro i t
    cases h : idx i with
    | inl p => simpa only [tr,frame,terminal,h,Sum.elim_inl,hAx p.1] using
        (Ax p.1).initial_endpoint p.2 t
    | inr p => simpa only [tr,frame,terminal,h,Sum.elim_inr,hCusp p.1] using
        (Cusp p.1).initial_endpoint p.2 t
  · intro k i t
    cases h : idx i with
    | inl p => simpa only [tr,frame,terminal,localMotion,part,h,Sum.elim_inl] using
        (Ax p.1).local_endpoint k p.2 t
    | inr p => simpa only [tr,frame,terminal,localMotion,part,h,Sum.elim_inr] using
        (Cusp p.1).local_endpoint k p.2 t
  · intro k i t
    cases h : idx i with
    | inl p => simpa only [tr,frame,terminal,region,part,h,Sum.elim_inl] using
        (Ax p.1).terminal_mem k p.2 t
    | inr p => simpa only [tr,frame,terminal,region,part,h,Sum.elim_inr] using
        (Cusp p.1).terminal_mem k p.2 t

end WP.Spectral.RelativeGeodesic
