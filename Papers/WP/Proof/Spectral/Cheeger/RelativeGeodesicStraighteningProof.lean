import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStraightening
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicWallFrontier
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStableSide
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicGeodesicFamily
import Papers.WP.Proof.External.Classical.ClosedCutArclength
import Papers.WP.Proof.External.Classical.ClosedCutSignedTransport

/-! The numerical and interface assembly in (M.2) on the original cut.
Placement, arclength identification and area transport are explicit inputs. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal MatrixGroups Manifold Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- The topological output of straightening before selecting the actual
frontier walls. The sides have stable labels off shrinking terminal
neighborhoods. This interface contains no length or signed-area estimate. -/
structure CutTerminalPlacement {n : ℕ} (D : Set (Space Γ C))
    (f : Fin n → ClosedLoop (Space Γ C)) (wallCarrier : Set (Space Γ C)) where
  motion : ℕ → CompactCutIsotopy Γ C
  annuli : StraighteningAnnulus f motion
  remnants : Set (Space Γ C)
  remnants_closed : IsClosed remnants
  remnants_dense_compl : Dense remnantsᶜ
  local_colors : LocallyStableColors (fun k => (motion k).imageSide D) remnants wallCarrier
  neighborhoods : ℕ → Set (Space Γ C)
  decreasing : Antitone neighborhoods
  measurable : ∀ k, MeasurableSet (neighborhoods k)
  null_intersection : canonicalArea Γ C (⋂ k, neighborhoods k) = 0
  contains_walls : ∀ k, wallCarrier ⊆ neighborhoods k
  contains_remnants : ∀ k, remnants ⊆ neighborhoods k
  labels_stable : ∀ n k, n ≤ k → ∀ x ∉ neighborhoods n,
    x ∈ (motion k).imageSide D ↔ x ∈ (motion n).imageSide D

namespace CutTerminalPlacement

variable {n : ℕ} {D : Set (Space Γ C)} {f : Fin n → ClosedLoop (Space Γ C)}
  {walls : Set (Space Γ C)} (P : CutTerminalPlacement D f walls)

/-- Recover the actual open limiting side from the eventual component labels. -/
def finalSide : Set (Space Γ C) :=
  regularLimitSide (fun k => (P.motion k).imageSide D) P.remnants

theorem open_finalSide : IsOpen P.finalSide := isOpen_regularLimitSide _ _

theorem regular_finalSide : interior (closure P.finalSide) = P.finalSide :=
  regularOpen_regularLimitSide _ _

theorem frontier_carried : frontier P.finalSide ⊆ walls :=
  (regularLimitSide_off_wall P.remnants_closed P.remnants_dense_compl P.local_colors).1

private theorem agreement (k : ℕ) (x : Space Γ C) (hx : x ∉ P.neighborhoods k) :
    x ∈ (P.motion k).imageSide D ↔ x ∈ P.finalSide :=
  regularLimitSide_agrees_off_neighborhood P.remnants_closed P.remnants_dense_compl
    P.local_colors P.contains_walls P.contains_remnants P.labels_stable k x hx

theorem agrees_from (k : ℕ) : (P.motion k).imageSide D \ P.finalSide ⊆ P.neighborhoods k :=
  fun x hx => Classical.byContradiction fun h => hx.2 ((P.agreement k x h).1 hx.1)

theorem agrees_to (k : ℕ) : P.finalSide \ (P.motion k).imageSide D ⊆ P.neighborhoods k :=
  fun x hx => Classical.byContradiction fun h => hx.2 ((P.agreement k x h).2 hx.1)

end CutTerminalPlacement

omit [IsCancelSMul Γ ℍ] in
private theorem loopLength_sum_eq_relative {n : ℕ} {D : Set (Space Γ C)}
    {f : Fin n → ClosedLoop (Space Γ C)}
    (hPart : ∀ i, (f i).trace ⊆ relativeInterior Γ C)
    (hDisj : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (hFrontier : frontier D = (⋃ i, (f i).trace))
    (hLengths : ∀ i, (f i).length =
      (Measure.hausdorffMeasure 1 : Measure (Space Γ C)) (f i).trace) :
    (∑ i, (f i).length) = relativeCutLength Γ C D := by
  have hSub : frontier D ⊆ relativeInterior Γ C := by
    rw [hFrontier]
    exact iUnion_subset hPart
  rw [relativeCutLength, inter_eq_left.mpr hSub, hFrontier, measure_iUnion hDisj]
  · simp_rw [hLengths, tsum_fintype]
  · exact fun i => ((isCompact_range (f i).map.continuous).isClosed).measurableSet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "ΓY" => pieceGroup Δ F z
local notation "CY" => pieceDomain Δ F z
local notation "X" => Space ΓY CY
local notation "wall" => finiteCutTrace Δ hf F hs hd z hz

/-- Topological placement for simple disjoint closed loops, given their
actual simple interior geodesic representatives. It concerns terminal
labels and annulus lifts on the same cut, independently of (M.2)'s budgets. -/
def CutTerminalIsotopyInput : Prop :=
  ∀ {n : ℕ} (D : Set X) (f : Fin n → ClosedLoop X),
    IsOpen D → interior (closure D) = D →
    (∀ i, (f i).Simple ∧ smoothClosedLoop ΓY CY (f i) ∧
      (f i).trace ⊆ relativeInterior ΓY CY) →
    Pairwise (fun i j => Disjoint (f i).trace (f j).trace) →
    frontier D = (⋃ i, (f i).trace) →
    ∀ rep : {i // (closedPieceLoopInOrbit (f i)).PositiveHomotopyLength} →
        Classes.Primitive ΓY,
      (∀ i, (primitiveLoop ΓY (Classes.representative ΓY (rep i))).UnorientedFreelyHomotopic
        (closedPieceLoopInOrbit (f i))) →
      ∀ S : Finset (Classes.Primitive ΓY),
        (∀ c, c ∈ S ↔
          (∃ i, rep i = c) ∧ ¬ Classes.trace ΓY c ⊆ frontier (imageDomain ΓY CY)) →
        (∀ c ∈ S, InjOn (OrbitSurface.projection ΓY ∘ (Classes.representative ΓY c).axis)
          (Ico 0 (Classes.length ΓY c))) →
        (∀ c ∈ S, ∀ d ∈ S, c ≠ d → Disjoint (wall c) (wall d)) →
        Nonempty (CutTerminalPlacement D f (⋃ c ∈ S, wall c))

/-- Disjoint interior geodesics have connected strips on their two sides
and collars avoiding the other finitely many geodesics. -/
def CutGeodesicWallInput : Prop :=
  ∀ S : Finset (Classes.Primitive ΓY),
    (∀ c ∈ S, range (Classes.representative ΓY c).axis ⊆ cutComponent Δ F z ∧
      InjOn (OrbitSurface.projection ΓY ∘ (Classes.representative ΓY c).axis)
        (Ico 0 (Classes.length ΓY c))) →
    (∀ c ∈ S, ∀ d ∈ S, c ≠ d → Disjoint (wall c) (wall d)) →
    ∀ c ∈ S, Nonempty (TwoSidedWall (wall c) (⋃ i ∈ S, wall i))

/-- Assemble the physical frontier and both inequalities of (M.2) from
simultaneous terminal placement and classical transport and arclength. -/
theorem finiteCut_straightening_of_terminal_isotopies
    (hPlace : CutTerminalIsotopyInput Δ hf F hs hd z hz)
    (hWalls : CutGeodesicWallInput Δ hf F hs hd z hz)
    (hTransport : SignedCutTransport ΓY CY)
    (hArclength : StraighteningArclength ΓY CY) :
    FiniteCutStraightening Δ hf F hs hd z hz := by
  classical
  intro D hSmooth hFinite
  obtain ⟨hOpen, hRegular, n, f, hCurves, hDisjoint, hFrontier⟩ := hSmooth
  let Essential := {i : Fin n // (closedPieceLoopInOrbit (f i)).PositiveHomotopyLength}
  let g : Essential → ClosedLoop X := fun i => f i
  have hgSimple (i : Essential) : (g i).Simple := (hCurves i).1
  have hgPositive (i : Essential) : (closedPieceLoopInOrbit (g i)).PositiveHomotopyLength :=
    i.property
  have hgDisj : Pairwise (fun i j : Essential => Disjoint (g i).trace (g j).trace) :=
    fun _ _ hij => hDisjoint (fun heq => hij (Subtype.ext heq))
  obtain ⟨rep, hRep, hAxis, hDisj, hLen⟩ :=
    finiteCut_geodesic_family_length_le Δ hf F hs hd z hz g hgSimple hgPositive hgDisj
  let S := (Finset.univ.image rep).filter
    (fun c => ¬ Classes.trace ΓY c ⊆ frontier (imageDomain ΓY CY))
  have hMem : ∀ c, c ∈ S ↔
      (∃ i, rep i = c) ∧ ¬ Classes.trace ΓY c ⊆ frontier (imageDomain ΓY CY) := by
    intro c
    simp [S]
  obtain ⟨P⟩ := hPlace D f hOpen hRegular hCurves hDisjoint hFrontier
    rep hRep S hMem (fun c hc => (hAxis c hc).2) hDisj
  obtain ⟨retained, hRet, hFrontierE⟩ := frontier_eq_biUnion_retained_walls S wall
    P.open_finalSide P.regular_finalSide P.frontier_carried (hWalls S hAxis hDisj)
  have hInterior : ∀ c ∈ S, wall c ⊆ relativeInterior ΓY CY := by
    intro c hc p hp
    rw [finiteCut_relativeInterior_eq Δ F z hz]
    change (p.val : OrbitSurface ΓY) ∈ componentOrbitImage Δ F z
    have hp' : p.val ∈ Classes.trace ΓY c := by
      rw [← finiteCutTrace_values Δ hf F hs hd z hz]
      exact ⟨p, hp, rfl⟩
    obtain ⟨x, hx, hxp⟩ := hp'
    exact ⟨x, (hAxis c hc).1 hx, hxp⟩
  let G : FiniteGeodesicPartition Δ hf F hs hd z hz P.finalSide :=
    ⟨retained, fun c hc => (hAxis c (hRet hc)).2,
      fun c hc d hd' hne => hDisj c (hRet hc) d (hRet hd') hne,
      fun c hc => hInterior c (hRet hc), P.open_finalSide, P.regular_finalSide, hFrontierE⟩
  have hLoopLength (i : Fin n) : (f i).length =
      (Measure.hausdorffMeasure 1 : Measure X) (f i).trace :=
    (hArclength (f i) (hCurves i).1 (hCurves i).2.1).1
  have hTotal := loopLength_sum_eq_relative (fun i => (hCurves i).2.2)
    hDisjoint hFrontier hLoopLength
  have hFin (i : Fin n) : (f i).length ≠ ⊤ := by
    apply ne_top_of_le_ne_top hFinite
    rw [← hTotal]
    exact Finset.single_le_sum
      (f := fun i => (f i).length) (fun _ _ => zero_le) (Finset.mem_univ i)
  refine ⟨P.finalSide, G, ?_, ?_⟩
  · have hSubSum : (∑ i : Essential, (g i).length) ≤ ∑ i, (f i).length := by
      rw [← Finset.sum_subtype (s := Finset.univ.filter
        (fun i : Fin n => (closedPieceLoopInOrbit (f i)).PositiveHomotopyLength))
        (p := fun i => (closedPieceLoopInOrbit (f i)).PositiveHomotopyLength)
        (by simp) (fun i => (f i).length)]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hComp : (∑ c ∈ retained, ENNReal.ofReal (Classes.length ΓY c)) ≤
        relativeCutLength ΓY CY D :=
      (Finset.sum_le_sum_of_subset hRet).trans (hLen.trans (hSubSum.trans_eq hTotal))
    change (∑ c ∈ retained, Classes.length ΓY c) ≤ _
    rw [← show (∑ c ∈ retained, (ENNReal.ofReal (Classes.length ΓY c)).toReal) =
        ∑ c ∈ retained, Classes.length ΓY c from
          Finset.sum_congr rfl (fun c _ => ENNReal.toReal_ofReal (Classes.length_pos ΓY c).le),
      ← ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    exact ENNReal.toReal_mono hFinite hComp
  · have : IsFiniteMeasure (canonicalArea ΓY CY) := ⟨
      lt_of_le_of_lt (canonicalArea_le_ambient Δ F z hz) (lt_top_iff_ne_top.mpr hf)⟩
    have hConvergence := side_area_tendsto_of_decreasing_neighborhoods
      (μ := canonicalArea ΓY CY) P.decreasing P.measurable
      (Subset.rfl : (⋂ k, P.neighborhoods k) ⊆ ⋂ k, P.neighborhoods k)
      P.null_intersection P.agrees_from P.agrees_to
    obtain ⟨sign, hSign, hSigned⟩ := hTransport (measure_ne_top _ _) D f hOpen hRegular
      hCurves hDisjoint hFrontier P.motion P.annuli
    simp_rw [P.annuli.endpointSweep_eq_signedSweep] at hSigned
    have hSpeed i : (P.annuli.trace i).originalSpeedIntegral = (f i).length.toReal := by
      apply (hArclength (f i) (hCurves i).1 (hCurves i).2.1).2 _ (P.annuli.frame i)
      intro t
      have hProj := P.annuli.projected 0 i 0 t
      rw [P.annuli.start, show ((0 : unitInterval) : ℝ) = 0 from rfl,
        (P.motion 0).start, Homeomorph.refl_apply] at hProj
      exact hProj
    have hArea := smaller_side_area_from_signed_sweeps (canonicalArea ΓY CY) D P.finalSide
      (fun k => (P.motion k).imageSide D) P.annuli.trace sign hSign hConvergence hSigned
    simp_rw [hSpeed] at hArea
    rw [← ENNReal.toReal_sum (fun i _ => hFin i), hTotal] at hArea
    exact hArea

end WP.Spectral.RelativeGeodesic
