import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicWaistDiskFrontier
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularSeams

/-! Removal of the entire finite family of short returning arcs followed by
the actual thin-collar choices of M.1. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Filter Metric MeasureTheory _root_.Topology unitInterval
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry

/-- The interval case of the tubular-neighborhood theorem for neat
submanifolds, with the tube shrunk into the prescribed relative open set.
On the actual finite-cut surface, a smooth proper arc is neat. Hirsch,
Differential Topology, Chapter 4, §6, Theorem 6.3. -/
def NeatProperArcTube (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) : Prop :=
  ∀ (a : C(I, Space Γ C)), smoothProperArc Γ C a →
    ∀ W : Set (Space Γ C), IsOpen W → range a ⊆ W →
      ∃ e : I × Ioo (-1 : ℝ) 1 → Space Γ C, IsOpenEmbedding e ∧
        range e ⊆ W ∧ ∀ t, e (t, ⟨0, by norm_num⟩) = a t

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "Y" => pieceDomain Δ F z
local notation "X" => Space Γ Y
local notation "K" => ConnectedComponents (boundary Γ Y)
local notation "μ" => canonicalArea Γ Y
local notation "ν" => (Measure.hausdorffMeasure 1 : Measure X)
local notation "ell" k:max => finiteCutBoundaryPeriod Δ F hs hd z hz k
def closingCuff (k : K) : Set (OrbitSurface Γ) :=
  let i := boundaryComponentLift Δ F hs hd z hz k
  OrbitSurface.projection Γ '' axisLift Δ i.val.1.val i.val.2

local notation "cuff" k:max => closingCuff Δ F hs hd z hz k
local notation "width" k:max => Real.arsinh (1 / Real.sinh (ell k / 2))

/-- A choice of thin strips whose seams meet the given smooth interface transversely
at finitely many points. The radius choice below supplies these witnesses. -/
def RegularClosingStrips {δ ε : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε) (R : ℝ) : Prop :=
  IsCompact (frontier (assignedRelativeSide E Q.strip Q.fill Q.empty)) ∧
  ∃ (n m : ℕ) (f : Fin n → ClosedLoop X) (a : Fin m → C(I, X)),
    (∀ j, (f j).Simple ∧ smoothClosedLoop Γ Y (f j) ∧ (f j).trace ⊆ relativeInterior Γ Y) ∧
    (∀ j, smoothProperArc Γ Y (a j)) ∧
    Pairwise (fun i j => Disjoint (f i).trace (f j).trace) ∧
    Pairwise (fun i j => Disjoint (range (a i)) (range (a j))) ∧
    (∀ i j, Disjoint (f i).trace (range (a j))) ∧
    frontier E = (⋃ j, (f j).trace) ∪ (⋃ j, range (a j)) ∧
    ∀ k, k ∈ Q.fill ∨ k ∈ Q.empty → ∃ r : ℝ, 0 < r ∧ r < width k ∧ r < R ∧
      Q.strip k = {x | infDist x.val (cuff k) < r} ∧
      {x | x ∈ frontier E ∧ infDist x.val (cuff k) = r}.Finite ∧
      (∀ j, ∃ p : ℝ → OrbitSurface Γ, Function.Periodic p 1 ∧
        (∀ t : I, p t.val = ((f j).map t).val) ∧
        (∀ t, regularOrbitCurveAt Γ p t) ∧
        ∀ t : I, infDist ((f j).map t).val (cuff k) = r →
          LocalFermiCuffGraph Δ F hs hd z hz k p t.val) ∧
      (∀ j, ∃ p : ℝ → OrbitSurface Γ, (∀ t : I, p t.val = (a j t).val) ∧
        (∀ t, t ∈ Icc (0 : ℝ) 1 → regularOrbitCurveAt Γ p t) ∧
        ∀ t : I, infDist (a j t).val (cuff k) = r →
          LocalFermiCuffGraph Δ F hs hd z hz k p t.val)

/-- The local disk construction for each original non-exiting proper arc.
Its frontier is the arc in the relative surface and its area is charged to
that same arc's interior length. -/
def FiniteCutReturningArcDisks : Prop :=
  ∀ (a : C(I, X)), smoothProperArc Γ Y a →
    ∀ δ : ℝ, 0 < δ → (∀ k : K, ell k ≤ δ) →
      (¬ ∃ t : I, cutClosingCollarWidth δ ≤ dist (a 0) (a t) ∧
        cutClosingCollarWidth δ ≤ dist (a t) (a 1)) →
      ν (range a ∩ relativeInterior Γ Y) ≠ ⊤ →
      ∃ D : Set X, IsClosed D ∧ closure (interior D) = D ∧ frontier D = range a ∧
        (μ).real D ≤ 2 * (ν (range a ∩ relativeInterior Γ Y)).toReal

/-- Given the local returning-arc disks, select the charged disk family and
construct the actual collar assignment. -/
theorem finiteCut_closing_execution_of_rounding_of_returning_disks
    (hTube : NeatProperArcTube Γ Y)
    (hDisk : FiniteCutReturningArcDisks Δ F hs hd z hz)
    (hRound : ∀ (δ ε : ℝ) (E : Set X), 0 < ε → SmoothRelativeCut Γ Y E →
      ∃ R : ℝ, 0 < R ∧ ∀ Q : CollarClosingGeometry Δ F hs hd z hz E δ ε,
        RegularClosingStrips Δ F hs hd z hz Q R →
        Nonempty (InteriorCornerRoundingGeometry Γ Y
          (assignedRelativeSide E Q.strip Q.fill Q.empty) ε)) :
    ∀ δ : ℝ, RelativeCutClosingExecutionInput Δ F hs hd z hz δ := by
  classical
  intro δ hδ hShort D hD hL ε hε
  obtain ⟨_, _, n, m, f, a, hf, ha, hff, haa, hfa, hFront⟩ := hD
  let escapes (b : C(I, X)) : Prop :=
    ∃ t : I, cutClosingCollarWidth δ ≤ dist (b 0) (b t) ∧
      cutClosingCollarWidth δ ≤ dist (b t) (b 1)
  let remove := Finset.univ.filter (fun i => ¬ escapes (a i))
  have hOldArc (i : Fin m) : range (a i) ⊆ frontier D := by
    rw [hFront]
    exact (subset_iUnion (fun j => range (a j)) i).trans subset_union_right
  have hDisks (i : Fin m) (hi : i ∈ remove) :=
    hDisk (a i) (ha i) δ hδ hShort (Finset.mem_filter.mp hi).2
      (ne_top_of_le_ne_top hL (measure_mono (inter_subset_inter_left _ (hOldArc i))))
  obtain ⟨P, hOwn, hRemoved⟩ :=
    select_relative_disk_clearing Γ Y f a ha haa hfa hFront remove hDisks hTube
  refine ⟨P, ?_⟩
  intro E hE hReg hEF
  have hGood (i : Fin m) (hDis : ∀ d, Disjoint (range (a i)) (P.disk d)) : escapes (a i) := by
    by_contra hi
    obtain ⟨d, hd⟩ := hRemoved i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    exact Set.disjoint_left.mp (hDis d) (mem_range_self 0) (hd (mem_range_self 0))
  obtain ⟨n', m', f', a', hf', ha', hff', haa', hfa', hFront', hContacts⟩ :=
    disk_clearing_surviving_interface Γ Y f a hf ha hff haa hfa hFront P hOwn hEF escapes hGood
  have hSmooth : SmoothRelativeCut Γ Y E :=
    ⟨hE, hReg, n', m', f', a', hf', fun j => (ha' j).1, hff', haa', hfa', hFront'⟩
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨R, hR, hFinish⟩ := hRound δ (ε / 2) E hε2 hSmooth
  have hArc (i : Fin m') : range (a' i) ⊆ frontier E := by
    rw [hFront']
    exact (subset_iUnion (fun j => range (a' j)) i).trans subset_union_right
  choose pf hPfPeriod hPf hPfReg using fun j => (hf' j).2.1
  choose pa hPa hPaReg _ _ using fun j => (ha' j).1.2.2.2.2
  let p := Sum.elim pf pa
  have hPReg (j : Fin n' ⊕ Fin m') (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      regularOrbitCurveAt Γ (p j) t := by
    cases j with
    | inl j => exact hPfReg j t
    | inr j => exact hPaReg j t ht
  choose τ hτ hτsmall hτreg using fun k =>
    finiteCut_exists_regular_curve_radii Δ F hs hd z hz k p hPReg R hR
  obtain ⟨Q, hQ⟩ := finiteCut_collarClosingGeometry_of_radii Δ F hs hd z hz hE a'
    (fun j => (ha' j).1) hArc haa' hContacts δ R (ε / 2) hR hε2 (fun j => (ha' j).2)
    τ hτ (fun k n => ⟨(hτsmall k n).1, (hτsmall k n).2.trans_le (min_le_right _ _)⟩)
  let active := Q.fill ∪ Q.empty
  have hSeams : IsCompact (⋃ k : active, frontier (Q.strip k.val)) :=
    isCompact_iUnion fun k => by
      obtain ⟨_, _, _, _, _, _, _, hK⟩ := hQ k.val (Finset.mem_union.mp k.property)
      exact hK
  have hOld : IsCompact (frontier E) := by
    rw [hFront']
    exact (isCompact_iUnion fun j => isCompact_range (f' j).map.continuous).union
      (isCompact_iUnion fun j => isCompact_range (a' j).continuous)
  have hCompact : IsCompact (frontier (assignedRelativeSide E Q.strip Q.fill Q.empty)) := by
    refine (hOld.union hSeams).of_isClosed_subset isClosed_frontier ?_
    intro x hx
    rcases frontier_after_finite_strip_assignment_subset E Q.strip Q.fill Q.empty
      hE Q.open_strip Q.separate Q.disjoint_strips hx with (hOld | hFill) | hEmpty
    · exact Or.inl hOld.1
    · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp hFill
      exact Or.inr (mem_iUnion.mpr ⟨⟨k, Finset.mem_union.mpr (Or.inl hk)⟩, hx.1⟩)
    · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp hEmpty
      exact Or.inr (mem_iUnion.mpr ⟨⟨k, Finset.mem_union.mpr (Or.inr hk)⟩, hx.1⟩)
  refine ⟨Q, hFinish Q ⟨hCompact, n', m', f', a', hf', fun j => (ha' j).1,
    hff', haa', hfa', hFront', ?_⟩⟩
  intro k hk
  obtain ⟨n, r, hr, hPos, hWidth, hSmall, hStrip, _⟩ := hQ k hk
  have hfDeriv (j : Fin n') (t : I) (ht : infDist ((f' j).map t).val (cuff k) = r) :
      deriv (fun s => infDist (pf j s) (cuff k)) t.val ≠ 0 := by
    apply hτreg k n (Sum.inl j) t
    change infDist (pf j t.val) (cuff k) = τ k n
    rwa [hPf, ← hr]
  have haDeriv (j : Fin m') (t : I) (ht : infDist (a' j t).val (cuff k) = r) :
      deriv (fun s => infDist (pa j s) (cuff k)) t.val ≠ 0 := by
    apply hτreg k n (Sum.inr j) t
    change infDist (pa j t.val) (cuff k) = τ k n
    rwa [hPa, ← hr]
  have hfGraph (j : Fin n') (t : I) (ht : infDist ((f' j).map t).val (cuff k) = r) :
      LocalFermiCuffGraph Δ F hs hd z hz k (pf j) t.val := by
    apply finiteCut_cuff_transverse_local_graph Δ F hs hd z hz k (pf j) t.val (hPfReg j t)
    · change infDist (pf j t.val) (cuff k) ∈ Ioo 0 (width k)
      rw [hPf, ht]
      exact ⟨hPos, hWidth⟩
    · exact hfDeriv j t ht
  have haGraph (j : Fin m') (t : I) (ht : infDist (a' j t).val (cuff k) = r) :
      LocalFermiCuffGraph Δ F hs hd z hz k (pa j) t.val := by
    apply finiteCut_cuff_transverse_local_graph Δ F hs hd z hz k (pa j) t.val (hPaReg j t t.property)
    · change infDist (pa j t.val) (cuff k) ∈ Ioo 0 (width k)
      rw [hPa, ht]
      exact ⟨hPos, hWidth⟩
    · exact haDeriv j t ht
  refine ⟨r, hPos, hWidth, hSmall, hStrip, ?_,
    fun j => ⟨pf j, hPfPeriod j, hPf j, hPfReg j, hfGraph j⟩,
    fun j => ⟨pa j, hPa j, hPaReg j, haGraph j⟩⟩
  have hF (j : Fin n') := (finiteCut_regular_cuff_contacts_finite Δ F hs hd z hz k
    (f' j).map (pf j) (hPf j) r (hfDeriv j)).image (f' j).map
  have hA (j : Fin m') := (finiteCut_regular_cuff_contacts_finite Δ F hs hd z hz k
    (a' j) (pa j) (hPa j) r (haDeriv j)).image (a' j)
  refine ((Set.finite_iUnion hF).union (Set.finite_iUnion hA)).subset ?_
  intro x hx
  obtain ⟨hxFront, hxR⟩ := hx
  rw [hFront', mem_union] at hxFront
  rcases hxFront with hxF | hxA
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hxF
    exact Or.inl (mem_iUnion.mpr ⟨j, t, hxR, rfl⟩)
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hxA
    exact Or.inr (mem_iUnion.mpr ⟨j, t, hxR, rfl⟩)

/-- Construct the charged disks and actual collar assignment using the
returning-arc disk theorem. -/
theorem finiteCut_closing_execution_of_rounding
    (hTube : NeatProperArcTube Γ Y)
    (hRound : ∀ (δ ε : ℝ) (E : Set X), 0 < ε → SmoothRelativeCut Γ Y E →
      ∃ R : ℝ, 0 < R ∧ ∀ Q : CollarClosingGeometry Δ F hs hd z hz E δ ε,
        RegularClosingStrips Δ F hs hd z hz Q R →
        Nonempty (InteriorCornerRoundingGeometry Γ Y
          (assignedRelativeSide E Q.strip Q.fill Q.empty) ε)) :
    ∀ δ : ℝ, RelativeCutClosingExecutionInput Δ F hs hd z hz δ :=
  finiteCut_closing_execution_of_rounding_of_returning_disks Δ F hs hd z hz hTube
    (finiteCut_nonexiting_arc_relative_disk Δ F z hz hs hd) hRound

end WP.Spectral.RelativeGeodesic
