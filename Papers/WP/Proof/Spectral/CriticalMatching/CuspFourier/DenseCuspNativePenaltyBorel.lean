import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativePenaltyProbability
import Papers.WP.Proof.External.GenuineMarkedLengthCut
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Borel sublevels of the Appendix R infimum in the actual spectral lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Stage1.DenseCuspZero

open WP WP.External WP.External.HyperbolicPacking WP.Critical
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.DenseGeometry

private def penaltyLengthRatio {n r : ℕ} (D : MulticurveCutData n r)
    (c : Fin D.components) (β : ℝ) (ℓ : Fin r → ℝ) : ℝ :=
  ((∑ i, ℓ i) + β * CutGraphData.cuspCount D c) /
    (2 * Real.pi * (2 * (D.genus c : ℝ) + (D.boundaryCount c : ℝ) - 2))

private theorem penaltyLengthRatio_isomorphism {n r : ℕ} {D E : MulticurveCutData n r}
    (I : D.Isomorphism E) (c : Fin D.components) (β : ℝ) (ℓ : Fin r → ℝ) :
    penaltyLengthRatio D c β ℓ = penaltyLengthRatio E (I.vertexEquiv c) β ℓ := by
  have hCusps : CutGraphData.cuspCount D c = CutGraphData.cuspCount E (I.vertexEquiv c) := by
    apply Fintype.card_congr ((Equiv.refl (Fin n)).subtypeEquiv ?_)
    intro j
    change D.cuspVertex j = c ↔ E.cuspVertex j = I.vertexEquiv c
    rw [← I.cusp_eq]
    exact I.vertexEquiv.injective.eq_iff.symm
  simp only [penaltyLengthRatio, hCusps, I.genus_eq, I.boundaryCount_eq]

private theorem penaltyUniqueSides_isomorphism {n r : ℕ} {D E : MulticurveCutData n r}
    (I : D.Isomorphism E) (c : Fin D.components)
    (hs : ∀ i, ∃! b : Fin 2, D.edgeVertex (i,b) = c) :
    ∀ i, ∃! b : Fin 2, E.edgeVertex (i,b) = I.vertexEquiv c := by
  intro i
  let shift (b : Fin 2) := if I.flip i then b.rev else b
  have inv (b : Fin 2) : shift (shift b) = b := by
    cases h : I.flip i <;> simp [shift, h]
  have hRead (b : Fin 2) : E.edgeVertex (i, shift b) = I.vertexEquiv (D.edgeVertex (i,b)) :=
    (I.edge_eq i b).symm
  obtain ⟨b, hb, hUnique⟩ := hs i
  refine ⟨shift b, (hRead b).trans (congrArg I.vertexEquiv hb), ?_⟩
  intro b' hb'
  have h := hRead (shift b')
  rw [inv] at h
  have hBack := hUnique (shift b') (I.vertexEquiv.injective (h.symm.trans hb'))
  simpa only [inv] using congrArg shift hBack

universe u v w z

section Region

variable (M : BorderedGeometry.{u,v}) (hc : M.surface.domain = univ)
  (l : SL2Lift (sourceDeck M.surface))
local instance : DiscreteTopology l.group := source_lift_discrete M.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free M.surface l

/-- The original marked centre with one side of each waist gives a genuine
native region and exactly its physical ratio. -/
theorem native_penalty_region_of_window {r n : ℕ} {L : ℝ}
    (labels : Fin n ≃ ParabolicCuspClass l.group) (σ : Window M r L)
    (c : Fin (descriptor M hc l labels σ).components)
    (hSides : ∀ i, ∃! b : Fin 2, (descriptor M hc l labels σ).edgeVertex (i,b) = c)
    (β : ℝ) : ∃ R : NativePenaltyRegion l.group,
      R.rank = r ∧ R.ratio β = ((∑ i, M.curves.length (σ.val i)) +
        β * CutGraphData.cuspCount (descriptor M hc l labels σ) c) /
        (2 * Real.pi * (2 * ((descriptor M hc l labels σ).genus c : ℝ) +
          ((descriptor M hc l labels σ).boundaryCount c : ℝ) - 2)) := by
  let Δ := l.group
  let f := nativeTuple M hc l σ
  let hi := nativeTuple_injective M hc l σ
  let hs := nativeTuple_simple M hc l σ
  let hd := nativeTuple_disjoint M hc l σ
  let hf := source_lift_finite_area M.surface hc l
  let D := descriptor M hc l labels σ
  let e := MarkedCut.componentEquiv Δ f hi hs hd hf labels
  let k := e.symm c
  have hOne (i : Fin r) : ∃! b : Fin 2, sideVertex Δ f hi hs hd (i,b) = k := by
    obtain ⟨b, hb, hUnique⟩ := hSides i
    change e (sideVertex Δ f hi hs hd (i,b)) = c at hb
    refine ⟨b, e.injective (hb.trans (e.apply_symm_apply c).symm), ?_⟩
    intro b' hb'
    exact hUnique b' ((congrArg e hb').trans (e.apply_symm_apply c))
  let R : NativePenaltyRegion Δ := ⟨r, f, hi, hs, hd, k, hOne⟩
  have hRead := NativePenaltyRegion.marked_readout Δ R hf labels
  have hCusp : R.cusps = CutGraphData.cuspCount D (e k) := hRead.2.1
  have hArea : (OrbitSurface.area Δ R.region).toReal =
      2 * Real.pi * (2 * (D.genus (e k) : ℝ) + (D.boundaryCount (e k) : ℝ) - 2) := hRead.2.2
  rw [show e k = c from e.apply_symm_apply c] at hCusp hArea
  have hLength (i : Fin r) : Classes.length Δ (f i) = M.curves.length (σ.val i) :=
    primitiveEquiv_length M.surface hc M.curves l (σ.val i)
  have hNonneg : 0 ≤ ∑ i, Classes.length Δ (R.waist i) :=
    Finset.sum_nonneg fun i _ => (Classes.length_pos _ _).le
  refine ⟨R, rfl, ?_⟩
  unfold NativePenaltyRegion.ratio
  rw [NativePenaltyRegion.perimeter_eq Δ R, ENNReal.toReal_ofReal hNonneg, hCusp, hArea]
  simp only [show ∀ i, Classes.length Δ (R.waist i) = M.curves.length (σ.val i) from hLength]
  rfl

end Region

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W : ClassicalWPSource SB) (T : MulticurveTopology.{u,v,w,z} G H)
  {g n : ℕ}

local notation "WP₀" => G.Moduli g n (fun _ => 0)
local notation "M" X:max => A.model g n X
local notation "l" X:max => chosenSourceLift (BorderedGeometry.surface (M X))
local instance (X : WP₀) : DiscreteTopology (l X).group := source_lift_discrete (M X).surface (l X)
local instance (X : WP₀) : IsCancelSMul (l X).group ℍ := source_lift_free (M X).surface (l X)

private abbrev PenaltyCentre {r : ℕ} (o : T.Orbit g n r) :=
  {c : Fin (T.cut o).components // 0 < r ∧ ∀ i, ∃! b : Fin 2, (T.cut o).edgeVertex (i,b) = c}

private def penaltyLengthTest {r : ℕ} (o : T.Orbit g n r) (c : PenaltyCentre T o)
    (β t : ℝ) (ℓ : Fin r → ℝ) : ℝ≥0∞ :=
  if penaltyLengthRatio (T.cut o) c.val β ℓ < t then 1 else 0

private theorem penaltyLengthTest_measurable {r : ℕ} (o : T.Orbit g n r)
    (c : PenaltyCentre T o) (β t : ℝ) : Measurable (penaltyLengthTest T o c β t) := by
  apply Measurable.ite _ measurable_const measurable_const
  have hRatio : Continuous (penaltyLengthRatio (T.cut o) c.val β) := by
    unfold penaltyLengthRatio
    exact ((continuous_finsetSum _ fun i _ => continuous_apply i).add continuous_const).div_const _
  exact measurableSet_Iio.preimage hRatio.measurable

private theorem native_penalty_shapeSum_pos_iff
    (labels : ∀ X : WP₀, Fin n ≃ ParabolicCuspClass (l X).group) {r : ℕ} (o : T.Orbit g n r)
    (c : PenaltyCentre T o) (L β t : ℝ) (X : WP₀) :
    0 < trueShapeLengthSum A hc labels (T.cut o) L (penaltyLengthTest T o c β t) X ↔
      ∃ σ : Window (M X) r L,
        Nonempty ((descriptor (M X) (hc g n X) (l X) (labels X) σ).Isomorphism (T.cut o)) ∧
        penaltyLengthRatio (T.cut o) c.val β (fun i => (M X).curves.length (σ.val i)) < t := by
  classical
  let F (σ : Window (M X) r L) :=
    if Nonempty ((descriptor (M X) (hc g n X) (l X) (labels X) σ).Isomorphism (T.cut o))
    then penaltyLengthTest T o c β t (fun i => (M X).curves.length (σ.val i)) else 0
  change (0 < ∑' σ, F σ) ↔ _
  constructor
  · contrapose!
    intro h
    have hz (σ : Window (M X) r L) : F σ = 0 := by
      by_cases hσ : Nonempty ((descriptor (M X) (hc g n X) (l X) (labels X) σ).Isomorphism (T.cut o))
      · simp only [F, ite_eq_left hσ, penaltyLengthTest, ite_eq_right (not_lt.mpr (h σ hσ))]
      · exact ite_eq_right hσ
    simp [hz]
  · rintro ⟨σ, hσ, hRatio⟩
    have hOne : F σ = 1 := by simp only [F, hσ, penaltyLengthTest, hRatio, ↓reduceIte]
    have h := ENNReal.le_tsum (f := F) σ
    rw [hOne] at h
    exact zero_lt_one.trans_le h

include T in
/-- The marked geodesic penalty in the original spectral source is Borel.
The strict sublevel is read by the true cut length law on the same sample. -/
theorem measurable_sourceNativeGeodesicPenalty
    (Slices : ClassicalBorderedSlices W) (hs : Stable g n)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (β : ℝ) (hβ : 0 ≤ β) :
    Measurable (sourceNativeGeodesicPenalty W β g n) := by
  classical
  obtain ⟨labels, hLabels⟩ := WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels A hc W g n hs
  apply measurable_of_Iio
  intro t
  let Whole := {X : WP₀ | wholeSurfacePenalty g n β < t}
  let Event {r : ℕ} (o : T.Orbit g n r) (c : PenaltyCentre T o) (L : ℕ) :=
    {X : WP₀ | 0 < trueShapeLengthSum A hc labels (T.cut o) (L : ℝ) (penaltyLengthTest T o c β t) X}
  have hExact : sourceNativeGeodesicPenalty W β g n ⁻¹' Iio t =
      Whole ∪ ⋃ (r : ℕ) (o : T.Orbit g n r) (c : PenaltyCentre T o) (L : ℕ), Event o c L := by
    ext X
    let Ls := sourceLift W g n hs X
    let Δ := Ls.group
    let whole := β * (Nat.card (ParabolicCuspClass Δ) : ℝ) / (OrbitSurface.area Δ univ).toReal
    let ratios := {whole} ∪ range (fun R : NativePenaltyRegion Δ => R.ratio β)
    have hNonempty : ratios.Nonempty := ⟨whole, Or.inl rfl⟩
    have hBdd : BddBelow ratios := by
      refine ⟨0, ?_⟩
      rintro p (hp | ⟨R, rfl⟩)
      · change p = whole at hp
        rw [hp]
        positivity
      · unfold NativePenaltyRegion.ratio
        positivity
    change sourceNativeGeodesicPenalty W β g n X < t ↔ _
    rw [source_native_geodesic_penalty_eq W β hs]
    change sInf ratios < t ↔ _
    rw [csInf_lt_iff hBdd hNonempty]
    simp only [mem_union, mem_iUnion, Whole, Event, mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, hpLt⟩
      rcases hp with (he | ⟨R, rfl⟩)
      · have h := source_native_whole_penalty_eq W hs X β
        change whole = wholeSurfacePenalty g n β at h
        exact Or.inl (h ▸ (mem_singleton_iff.mp he ▸ hpLt))
      · by_cases hZero : R.rank = 0
        · have h := native_penalty_region_ratio_of_rank_zero Δ R hZero β
          have hw := source_native_whole_penalty_eq W hs X β
          exact Or.inl ((h.trans hw) ▸ hpLt)
        · obtain ⟨R', hRank, _, hTransport⟩ := native_penalty_region_transport (M X) (hc g n X)
            Ls (l X) R
          let L := Nat.ceil (∑ i, Classes.length (l X).group (R'.waist i))
          have hL (i : Fin R'.rank) : Classes.length (l X).group (R'.waist i) ≤ (L : ℝ) := by
            refine (Finset.single_le_sum (fun j _ => (Classes.length_pos _ _).le) (Finset.mem_univ i)).trans ?_
            exact Nat.le_ceil _
          obtain ⟨σ, c, _, hSides, _, _, hRatio⟩ := actual_native_penalty_region_shape (M X)
            (hc g n X) (l X) (labels X) R' (L : ℝ) β hL
          obtain ⟨o, hIso, _⟩ := exists_unique_catalogue A T hc X (labels X) σ
          let I := hIso.some
          let C : PenaltyCentre T o := ⟨I.vertexEquiv c, by omega, penaltyUniqueSides_isomorphism I c hSides⟩
          refine Or.inr ⟨R'.rank, o, C, L, (native_penalty_shapeSum_pos_iff T labels o C L β t X).mpr ?_⟩
          refine ⟨σ, hIso, ?_⟩
          change penaltyLengthRatio (T.cut o) (I.vertexEquiv c) β
            (fun i => (M X).curves.length (σ.val i)) < t
          rw [← penaltyLengthRatio_isomorphism I c β]
          unfold penaltyLengthRatio
          rw [← hRatio]
          exact (hTransport β).trans_lt hpLt
    · rintro (hWhole | ⟨r, o, C, L, hL⟩)
      · have h := source_native_whole_penalty_eq W hs X β
        change whole = wholeSurfacePenalty g n β at h
        refine ⟨whole, Or.inl rfl, ?_⟩
        rw [h]
        exact hWhole
      · obtain ⟨σ, ⟨I⟩, hRatio⟩ := (native_penalty_shapeSum_pos_iff T labels o C L β t X).mp hL
        let c := I.vertexEquiv.symm C.val
        have hSides := penaltyUniqueSides_isomorphism I.symm C.val C.property.2
        obtain ⟨R, _, hRead⟩ := native_penalty_region_of_window (M X) (hc g n X) (l X)
          (labels X) σ c hSides β
        have hLess : R.ratio β < t := by
          rw [hRead]
          change penaltyLengthRatio (descriptor (M X) (hc g n X) (l X) (labels X) σ) c β _ < t
          rw [penaltyLengthRatio_isomorphism I, I.vertexEquiv.apply_symm_apply]
          exact hRatio
        obtain ⟨R', _, _, hTransport⟩ := native_penalty_region_transport (M X) (hc g n X)
          (l X) Ls R
        exact ⟨R'.ratio β, Or.inr ⟨R', rfl⟩, (hTransport β).trans_lt hLess⟩
  rw [hExact]
  have hWhole : MeasurableSet Whole := by
    change MeasurableSet ((fun _ : WP₀ => wholeSurfacePenalty g n β) ⁻¹' Iio t)
    exact measurableSet_Iio.preimage measurable_const
  refine hWhole.union (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun o =>
    MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun L => ?_)
  have hLaw := WP.V5.Stage1.TrueCutClassical.genuine_marked_length_cut A hc W Slices labels hs
    hLabels h11 h20 r (T.cut o) (T.cut_stable o) (T.cut_connected o) (T.cut_euler o)
    (L : ℝ) (penaltyLengthTest T o c β t) (penaltyLengthTest_measurable T o c β t)
  exact measurableSet_Ioi.preimage hLaw.1

end WP.V5.Stage1.DenseCuspZero
