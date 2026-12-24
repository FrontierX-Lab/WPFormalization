import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAxialFamiliesPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAxialClassTerminalBlock

/-! The original axial interfaces, including both repeated interior classes
and actual cuff classes, give the exact simultaneous terminal placement. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
open Function Metric Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicCollar
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.FermiCollar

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

include hf hs hd hz in
/-- The finite original axial family has its original terminal placement
once its mutually separated physical bands have been selected. Every
cuff is included among the actual remnants; every selected interior trace
is on the original literal carrier. -/
theorem finiteCut_terminalPlacement_of_original_axial_bands
    {n m : ℕ} (nClass : Fin m → ℕ) (hn : ∀ j, 0 < nClass j)
    (idx : Fin n ≃ (Σ j : Fin m, Fin (nClass j)))
    (D : Set X) (f : Fin n → ClosedLoop X) (hFront : frontier D = ⋃ i, (f i).trace)
    (hSimple : ∀ i, (f i).Simple) (hSmooth : ∀ i, smoothClosedLoop Γ C (f i))
    (hInside : ∀ i, (f i).trace ⊆ relativeInterior Γ C)
    (hDis : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (c : Fin m → Classes.Primitive Γ) (hc : Injective c)
    (hRep : ∀ j i, (primitiveLoop Γ (Classes.representative Γ (c j))).UnorientedFreelyHomotopic
      (closedPieceLoopInOrbit (f (idx.symm ⟨j,i⟩))))
    (S : Finset (Classes.Primitive Γ))
    (hS : ∀ a, a ∈ S ↔ (∃ j, c j = a) ∧ ¬ Classes.trace Γ a ⊆ frontier (imageDomain Γ C))
    (ρ lo hi R₀ : Fin m → ℝ) (hρPos : ∀ j, 0 < ρ j)
    (hLo : ∀ j, -(ρ j) < lo j) (hHi : ∀ j, hi j < ρ j)
    (hR₀ : ∀ j, R₀ j ∈ Ioo (lo j) (hi j)) :
    let raw (j : Fin m) := Classes.representative Γ (c j)
    let γ (j : Fin m) := (deckEquiv Γ).symm (raw j).deck
    let hγ (j : Fin m) := representedAxis_hyperbolic Γ (raw j) (γ j)
      ((deckEquiv Γ).apply_symm_apply (raw j).deck).symm
    let P (j : Fin m) := conjugator (γ j) (hγ j)
    (∀ j, ρ j ≤ Real.arsinh (1 / Real.sinh (translationLength (γ j : SL(2, ℝ)) / 2))) →
    (Pairwise (fun j l => Disjoint (cthickening (ρ j) (Classes.trace Γ (c j)))
      (cthickening (ρ l) (Classes.trace Γ (c l))))) →
    (∀ j (a : ℝ), 0 < a → a ≤ 1 → ∀ r ∈ Ioo (lo j) (hi j), ∀ s : ℝ,
      π (P j • fermiPoint (a*r) s) ∈ interior (imageDomain Γ C)) →
    Nonempty (CutTerminalPlacement D f (⋃ a ∈ S, finiteCutTrace Δ hf F hs hd z hz a)) := by
  classical
  let raw (j : Fin m) := Classes.representative Γ (c j)
  let γ (j : Fin m) := (deckEquiv Γ).symm (raw j).deck
  have hRaw (j : Fin m) : (raw j).deck = deckEquiv Γ (γ j) :=
    ((deckEquiv Γ).apply_symm_apply (raw j).deck).symm
  let hγ (j : Fin m) := representedAxis_hyperbolic Γ (raw j) (γ j) (hRaw j)
  let P (j : Fin m) := conjugator (γ j) (hγ j)
  let fClass (j : Fin m) (i : Fin (nClass j)) := f (idx.symm ⟨j,i⟩)
  dsimp only
  intro hρ hTubes hScaled
  choose q rev hq hReg hDeck hProj hQSimple hQRange using fun j i =>
    exists_actual_aligned_regular_lift_of_primitive_representative (fClass j i)
      (hSimple (idx.symm ⟨j,i⟩)) (hSmooth (idx.symm ⟨j,i⟩)) (c j) (hRep j i)
  have hQInside (j : Fin m) (i : Fin (nClass j)) (t : ℝ) :
      π (q j i t) ∈ interior (imageDomain Γ C) := by
    have he : π (q j i t) ∈ (closedPieceLoopInOrbit (fClass j i)).trace :=
      hQRange j i ▸ mem_range_self t
    obtain ⟨s,hs'⟩ := he
    have hh := hInside (idx.symm ⟨j,i⟩) (mem_range_self s)
    rw [finiteCut_relativeInterior_eq Δ F z hz] at hh
    rw [← hs',← componentOrbitImage_eq_domain_interior Δ F z hz]
    exact hh
  have hPair : Pairwise (fun a b : (Σ j : Fin m, Fin (nClass j)) =>
      Disjoint (range (π ∘ q a.1 a.2)) (range (π ∘ q b.1 b.2))) := by
    intro a b hab
    rw [hQRange,hQRange]
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,ht⟩
    have he : (fClass b.1 b.2).map t = (fClass a.1 a.2).map s := Subtype.ext ht
    exact disjoint_left.mp (hDis (fun h => hab (idx.symm.injective h))) (mem_range_self s) ⟨t,he⟩
  have hClasses : Pairwise (fun j l => ∀ a : Γ,
      ((a⁻¹ * γ l * a : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ j : SL(2, ℝ))) := by
    intro j l hjl a
    have hPrimitive : ∀ b : Γ, ∀ k : ℕ, 2 ≤ k → b ^ k ≠ γ l := by
      intro b k hk he
      apply (raw l).primitive (deckEquiv Γ b) k hk
      rw [← map_pow,he,← hRaw]
    apply different_original_primitive_class_avoids_cyclic_deck Γ (γ j) (γ l) hPrimitive ?_ a
    rintro ⟨d,he | he⟩
    · apply hjl
      apply hc
      rw [← Classes.class_representative Γ (c j),← Classes.class_representative Γ (c l)]
      apply (Classes.class_eq_iff Γ (raw j) (raw l)).mpr
      refine ⟨deckEquiv Γ d,Or.inl ?_⟩
      rw [hRaw j,hRaw l]
      simpa only [map_mul,map_inv] using congrArg (deckEquiv Γ) he
    · apply hjl
      apply hc
      rw [← Classes.class_representative Γ (c j),← Classes.class_representative Γ (c l)]
      apply (Classes.class_eq_iff Γ (raw j) (raw l)).mpr
      refine ⟨deckEquiv Γ d,Or.inr ?_⟩
      rw [hRaw j,hRaw l]
      simpa only [map_mul,map_inv] using congrArg (deckEquiv Γ) he
  let Rail (j : Fin m) (r : ℝ) := range (fun s : ℝ => π (P j • fermiPoint r s))
  have hRailIn (j : Fin m) (r : ℝ) (hr : r ∈ Ioo (lo j) (hi j)) :
      Rail j r ⊆ interior (imageDomain Γ C) := by
    rintro _ ⟨s,rfl⟩
    simpa only [one_mul] using hScaled j 1 zero_lt_one le_rfl r hr s
  have hAxis (j : Fin m) : π '' range (hyperbolicAxis (γ j) (hγ j)) = Classes.trace Γ (c j) :=
    congrArg (fun T : Set ℍ => π '' T) (representedAxis_range_eq Γ (raw j) (γ j) (hγ j) (hRaw j)).symm
  have hRailInTube (j : Fin m) (r : ℝ) (hr : r ∈ Ioo (lo j) (hi j)) :
      Rail j r ⊆ cthickening (ρ j) (Classes.trace Γ (c j)) := by
    rintro _ ⟨s,rfl⟩
    apply thickening_subset_cthickening (ρ j) _
    rw [← hAxis]
    apply (mem_thickening_iff_infDist_lt ((range_nonempty (hyperbolicAxis (γ j) (hγ j))).image π)).mpr
    change π (P j • fermiPoint r s) ∈ {x | infDist x (π '' range (hyperbolicAxis (γ j) (hγ j))) < ρ j}
    rw [← projection_image_metric_tube Γ _ (range_nonempty (hyperbolicAxis (γ j) (hγ j))) (ρ j)]
    refine ⟨P j • fermiPoint r s,?_,rfl⟩
    change infDist (P j • fermiPoint r s) (range (hyperbolicAxis (γ j) (hγ j))) < ρ j
    rw [show infDist (P j • fermiPoint r s) (range (hyperbolicAxis (γ j) (hγ j))) = |r| from
      by simpa only [one_mul] using conjugated_fermi_axis_distance (γ j) (hγ j) 1 r s]
    exact abs_lt.mpr ⟨(hLo j).trans hr.1,hr.2.trans (hHi j)⟩
  have hSeparated : Pairwise (fun j l : Fin m => ∀ r ∈ Ioo (lo j) (hi j),
      ∀ s ∈ Ioo (lo l) (hi l), Disjoint (Rail j r) (Rail l s)) := by
    intro j l hjl r hr s hs
    exact (hTubes hjl).mono (hRailInTube j r hr) (hRailInTube l s hs)
  obtain ⟨A,r,hDistinct,hRad,hPlaced⟩ :=
    exists_actual_axial_families_placement Δ F z hz nClass γ hγ q hq hReg hQSimple hDeck
      hQInside hPair hClasses ρ lo hi R₀ hLo hHi hR₀ hρ hRailIn
      hSeparated
  have hBlocks (j : Fin m) : ∃ B : AxialClassTerminalBlock (fClass j) (c j), B.initialMotion = A ∧
      ∀ k, B.region k ⊆ cthickening (ρ j) (Classes.trace Γ (c j)) :=
    exists_actual_axial_class_terminal_block_of_placed (hn j) (fClass j) (c j) A (ρ j) (hρPos j)
      (q j) (rev j) (hq j) (hQSimple j) (hProj j) (r j) (hDistinct j)
      (fun i => abs_lt.mpr ⟨(hLo j).trans (hRad j i).1,(hRad j i).2.trans (hHi j)⟩)
      (hρ j) (hDeck j) (hPlaced j) (fun a ha ha' i s => hScaled j a ha ha' (r j i) (hRad j i) s)
  choose B hBA hBWidth using hBlocks
  let ignoredPart (j : Fin m) : Set X := if Classes.trace Γ (c j) ⊆ frontier (imageDomain Γ C)
    then Subtype.val ⁻¹' Classes.trace Γ (c j) else ∅
  let ignored : Set X := ⋃ j, ignoredPart j
  let region (j : Fin m) (k : ℕ) := (B j).region k
  let localMotion (k : ℕ) (j : Fin m) := (B j).localMotion k
  have hRegionDis (k : ℕ) : (univ : Set (Fin m)).PairwiseDisjoint (fun j => region j k) := by
    intro j _ l _ hjl
    exact (hTubes hjl).mono (hBWidth j k) (hBWidth l k)
  have hTrace (j : Fin m) :
      (Subtype.val ⁻¹' Classes.trace Γ (c j) : Set X) = finiteCutTrace Δ hf F hs hd z hz (c j) := by
    let wall : Set X := finiteCutTrace Δ hf F hs hd z hz (c j)
    have he : (Subtype.val '' wall : Set (OrbitSurface Γ)) = Classes.trace Γ (c j) :=
      finiteCutTrace_values Δ hf F hs hd z hz (c j)
    change _ = wall
    rw [← he]
    exact Set.preimage_image_eq wall Subtype.val_injective
  have hLimit :
      (⋃ j, ⋂ k, Subtype.val ⁻¹' region j k : Set X) =
        (⋃ a ∈ S, finiteCutTrace Δ hf F hs hd z hz a) ∪ ignored := by
    have he (j : Fin m) : (⋂ k, Subtype.val ⁻¹' region j k : Set X) =
        Subtype.val ⁻¹' Classes.trace Γ (c j) := by
      rw [← preimage_iInter]
      exact congrArg (fun T : Set (OrbitSurface Γ) => Subtype.val ⁻¹' T) (B j).region_limit
    simp only [he]
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      by_cases h : Classes.trace Γ (c j) ⊆ frontier (imageDomain Γ C)
      · exact Or.inr (mem_iUnion.mpr ⟨j,by change x ∈ ignoredPart j; dsimp only [ignoredPart]; rw [ite_eq_left h]; exact hj⟩)
      · exact Or.inl (mem_iUnion₂.mpr ⟨c j,(hS (c j)).mpr ⟨⟨j,rfl⟩,h⟩,hTrace j ▸ hj⟩)
    · rintro (hx | hx)
      · obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp hx
        obtain ⟨⟨j,rfl⟩,_⟩ := (hS a).mp ha
        exact mem_iUnion.mpr ⟨j,(hTrace j).symm ▸ hx⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        change x ∈ ignoredPart j at hj
        by_cases h : Classes.trace Γ (c j) ⊆ frontier (imageDomain Γ C)
        · dsimp only [ignoredPart] at hj
          rw [ite_eq_left h] at hj
          exact mem_iUnion.mpr ⟨j,hj⟩
        · dsimp only [ignoredPart] at hj
          rw [ite_eq_right h] at hj
          exact ((notMem_empty x) hj).elim
  have hIgnored : ignored ⊆ boundary Γ C ∪ ∅ := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    change x ∈ ignoredPart j at hj
    by_cases h : Classes.trace Γ (c j) ⊆ frontier (imageDomain Γ C)
    · dsimp only [ignoredPart] at hj
      rw [ite_eq_left h] at hj
      change x.val ∈ Classes.trace Γ (c j) at hj
      exact Or.inl (h hj)
    · dsimp only [ignoredPart] at hj
      rw [ite_eq_right h] at hj
      exact ((notMem_empty x) hj).elim
  have hIgnoredClosed : IsClosed ignored := isClosed_iUnion_of_finite fun j => by
    by_cases h : Classes.trace Γ (c j) ⊆ frontier (imageDomain Γ C)
    · dsimp only [ignoredPart]
      rw [ite_eq_left h,← (B j).region_limit]
      exact (isClosed_iInter (B j).region_closed).preimage continuous_subtype_val
    · dsimp only [ignoredPart]
      rw [ite_eq_right h]
      exact isClosed_empty
  let cls (i : Fin n) := (idx i).1
  let within (i : Fin n) := (idx i).2
  let tr (i : Fin n) := (B (cls i)).trace (within i)
  let frame (i : Fin n) := (B (cls i)).frame (within i)
  let deck (i : Fin n) := (B (cls i)).deck (within i)
  let terminal (k : ℕ) (i : Fin n) := (B (cls i)).terminal k (within i)
  exact ⟨finiteCut_terminalPlacement_of_selected_walls Δ hf F hs hd z hz D f S ignored ∅ Set.finite_empty
    hIgnored (fun a ha => ((hS a).mp ha).2) hFront A localMotion region cls
    (fun j => (B j).region_closed) (fun j => (B j).region_antitone) hRegionDis
    (fun k j => (B j).local_fixed k) hLimit hIgnoredClosed tr frame deck
    (fun i => (B (cls i)).deck_point (within i))
    (fun i t => by simpa only [fClass,cls,within,idx.symm_apply_apply] using
      (B (cls i)).initial_projection (within i) t)
    terminal (fun k i => (B (cls i)).terminal_model k (within i))
    (fun i t => by rw [← hBA (cls i)]; exact (B (cls i)).initial_endpoint (within i) t)
    (fun k i => (B (cls i)).local_endpoint k (within i))
    (fun k i => (B (cls i)).terminal_mem k (within i))⟩

end WP.Spectral.RelativeGeodesic
