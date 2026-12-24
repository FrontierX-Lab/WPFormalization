import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiSideTransport
import Papers.WP.Proof.Geometry.ActualConvexDomainCanonicalArea
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSurgery

/-! Signed side transport and parallel cancellation for ordered crossings of
embedded Fermi cylinders in the original cut surface. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory WP.Geometry.HyperbolicModel
open WP.V5.Spectral.CollarInflation WP.V5.Spectral.RelativeCollar
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups Topology

namespace WP.Spectral.RelativeGeodesic

/-- The side in a nested stack of subgraph sectors, empty above the largest
sector. The opposite phase is its complement in the fixed enclosing band. -/
def alternatingRegion {X : Type*} (sector : ℕ → Set X) : ℕ → Set X
  | 0 => ∅
  | n + 1 => sector n \ alternatingRegion sector n

private theorem alternatingRegion_subset {X : Type*} {sector : ℕ → Set X}
    (hSector : Monotone sector) (n : ℕ) : alternatingRegion sector n ⊆ sector n := by
  cases n with
  | zero => exact empty_subset _
  | succ n => exact sdiff_subset.trans (hSector (Nat.le_succ n))

theorem measurableSet_alternatingRegion {X : Type*} [MeasurableSpace X]
    {sector : ℕ → Set X} (hSector : ∀ i, MeasurableSet (sector i)) (n : ℕ) :
    MeasurableSet (alternatingRegion sector n) := by
  induction n with
  | zero => exact MeasurableSet.empty
  | succ n ih => exact (hSector n).diff ih

private theorem measureReal_alternatingRegion_succ {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {sector : ℕ → Set X}
    (hMono : Monotone sector) (hSector : ∀ i, MeasurableSet (sector i)) (n : ℕ) :
    μ.real (alternatingRegion sector (n + 1)) =
      μ.real (sector n) - μ.real (alternatingRegion sector n) :=
  measureReal_sdiff (alternatingRegion_subset hMono n)
    (measurableSet_alternatingRegion hSector n)

/-- For an ordered stack the exact change of area is the sum of the
individual changes, with signs alternating from the outermost graph. -/
theorem alternatingRegion_signed_transport {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {old new : ℕ → Set X}
    (hOldMono : Monotone old) (hNewMono : Monotone new)
    (hOld : ∀ i, MeasurableSet (old i)) (hNew : ∀ i, MeasurableSet (new i)) (n : ℕ) :
    μ.real (alternatingRegion new n) - μ.real (alternatingRegion old n) =
      ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - i) * (μ.real (new i) - μ.real (old i)) := by
  induction n with
  | zero => simp [alternatingRegion]
  | succ n ih =>
    rw [measureReal_alternatingRegion_succ μ hNewMono hNew,
      measureReal_alternatingRegion_succ μ hOldMono hOld, Finset.sum_range_succ]
    have hSign : (∑ i ∈ Finset.range n,
        (-1 : ℝ) ^ (n + 1 - 1 - i) * (μ.real (new i) - μ.real (old i))) =
        -∑ i ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - i) *
          (μ.real (new i) - μ.real (old i)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have he : n + 1 - 1 - i = n - 1 - i + 1 := by omega
      rw [he, pow_succ]
      ring
    rw [hSign, ← ih]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    ring

/-- Coincident parallel copies cancel in pairs. The remaining side is the
single subgraph sector exactly when the multiplicity is odd. -/
theorem alternatingRegion_constant {X : Type*} (sector : Set X) (n : ℕ) :
    alternatingRegion (fun _ => sector) n = if n % 2 = 0 then ∅ else sector := by
  induction n with
  | zero => simp [alternatingRegion]
  | succ n ih =>
    change sector \ alternatingRegion (fun _ => sector) n =
      if (n + 1) % 2 = 0 then ∅ else sector
    rw [ih]
    by_cases hp : n % 2 = 0
    · have hn : (n + 1) % 2 ≠ 0 := by omega
      simp [hp, hn]
    · have hn : (n + 1) % 2 = 0 := by omega
      simp [hp, hn]

/-- The real areas of ordered sectors pass to the limit under individual
area convergence. This applies also when all limiting sectors coincide. -/
theorem tendsto_measureReal_alternatingRegion {X : Type*} [MeasurableSpace X]
    {ι : Type*} {l : Filter ι} (μ : Measure X) [IsFiniteMeasure μ]
    {sector : ι → ℕ → Set X} {terminal : ℕ → Set X}
    (hMono : ∀ t, Monotone (sector t)) (hTerminalMono : Monotone terminal)
    (hSets : ∀ t i, MeasurableSet (sector t i))
    (hTerminal : ∀ i, MeasurableSet (terminal i))
    {n : ℕ} (hLimit : ∀ i < n,
      Tendsto (fun t => μ.real (sector t i)) l (𝓝 (μ.real (terminal i)))) :
    Tendsto (fun t => μ.real (alternatingRegion (sector t) n)) l
      (𝓝 (μ.real (alternatingRegion terminal n))) := by
  induction n with
  | zero => simpa only [alternatingRegion] using (tendsto_const_nhds :
      Tendsto (fun _ : ι => μ.real (∅ : Set X)) l (𝓝 (μ.real (∅ : Set X))))
  | succ n ih =>
    simp_rw [measureReal_alternatingRegion_succ μ (hMono _) (hSets _),
      measureReal_alternatingRegion_succ μ hTerminalMono hTerminal]
    exact (hLimit n (Nat.lt_succ_self n)).sub (ih fun i hi => hLimit i (Nat.lt_succ_of_lt hi))

/-- Moving finitely many disjoint patches while keeping the rest of a side
fixed adds their real signed area changes. -/
theorem signed_transport_disjoint_patches {X : Type*} [MeasurableSpace X] {ι : Type*}
    (μ : Measure X) [IsFiniteMeasure μ] (patches : Finset ι)
    {outside : Set X} {band old new : ι → Set X}
    (hBands : Set.PairwiseDisjoint (↑patches) band)
    (hOutside : ∀ i ∈ patches, Disjoint outside (band i))
    (hOldSub : ∀ i ∈ patches, old i ⊆ band i) (hNewSub : ∀ i ∈ patches, new i ⊆ band i)
    (hOld : ∀ i ∈ patches, MeasurableSet (old i))
    (hNew : ∀ i ∈ patches, MeasurableSet (new i)) :
    μ.real (outside ∪ ⋃ i ∈ patches, new i) - μ.real (outside ∪ ⋃ i ∈ patches, old i) =
      ∑ i ∈ patches, (μ.real (new i) - μ.real (old i)) := by
  classical
  have hReal (piece : ι → Set X) (hSub : ∀ i ∈ patches, piece i ⊆ band i)
      (hMeas : ∀ i ∈ patches, MeasurableSet (piece i)) :
      μ.real (outside ∪ ⋃ i ∈ patches, piece i) =
        μ.real outside + ∑ i ∈ patches, μ.real (piece i) := by
    have hD : Disjoint outside (⋃ i ∈ patches, piece i) := by
      simp only [disjoint_iUnion_right]
      exact fun i hi => (hOutside i hi).mono_right (hSub i hi)
    have hP : Set.PairwiseDisjoint (↑patches) piece := fun i hi j hj hne =>
      (hBands hi hj hne).mono (hSub i hi) (hSub j hj)
    rw [measureReal_union hD (patches.measurableSet_biUnion hMeas)
      (measure_ne_top μ _) (measure_ne_top μ _),
      measureReal_biUnion_finset hP hMeas (fun _ _ => measure_ne_top μ _)]
  rw [hReal new hNewSub hNew, hReal old hOldSub hOld, Finset.sum_sub_distrib]
  ring


open ConvexDomain

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- A Fermi cylinder embedded in the actual cut. Its angular coordinate is
taken in one half-open fundamental interval. -/
structure FermiParallelBand (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ) where
  axis : SL(2, ℝ)
  length : ℝ
  lower : ℝ
  upper : ℝ
  length_pos : 0 < length
  injOn : InjOn (actualFermiMap Γ axis length)
    (fermiGraphSector lower (fun _ => upper))
  image_subset : actualFermiMap Γ axis length '' fermiGraphSector lower (fun _ => upper)
    ⊆ imageDomain Γ C

namespace FermiParallelBand

variable (B : FermiParallelBand Γ C)

/-- The subgraph in the orbit-space cut, including the boundary graph. -/
def sector (radial : ℝ → ℝ) : Set (Space Γ C) :=
  Subtype.val ⁻¹' (actualFermiMap Γ B.axis B.length '' fermiGraphSector B.lower radial)

private theorem domainSector_mono {radial₁ radial₂ : ℝ → ℝ}
    (h : ∀ θ ∈ Ico (0 : ℝ) 1, radial₁ θ ≤ radial₂ θ) :
    fermiGraphSector B.lower radial₁ ⊆ fermiGraphSector B.lower radial₂ :=
  fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.trans (h _ hp.1)⟩

theorem sector_mono {radial₁ radial₂ : ℝ → ℝ}
    (h : ∀ θ ∈ Ico (0 : ℝ) 1, radial₁ θ ≤ radial₂ θ) :
    B.sector radial₁ ⊆ B.sector radial₂ :=
  preimage_mono (image_mono (B.domainSector_mono h))

theorem measurableSet_sector {radial : ℝ → ℝ} (hRadial : Continuous radial)
    (hUpper : ∀ θ ∈ Ico (0 : ℝ) 1, radial θ ≤ B.upper) :
    MeasurableSet (B.sector radial) := by
  exact measurable_subtype_coe
    ((measurableSet_fermiGraphSector _ hRadial.measurable).image_of_continuousOn_injOn
      (actual_fermi_map_continuous Γ B.axis B.length).continuousOn
      (B.injOn.mono (B.domainSector_mono hUpper)))

private theorem canonicalArea_sector (hC : Invariant Γ C) (hc : IsClosed C)
    {radial : ℝ → ℝ} (hUpper : ∀ θ ∈ Ico (0 : ℝ) 1, radial θ ≤ B.upper) :
    canonicalArea Γ C (B.sector radial) =
      OrbitSurface.area Γ
        (actualFermiMap Γ B.axis B.length '' fermiGraphSector B.lower radial) := by
  rw [canonicalArea_apply Γ C hC hc]
  congr 1
  apply subset_antisymm (image_preimage_subset _ _)
  intro x hx
  have hxC := B.image_subset (image_mono (B.domainSector_mono hUpper) hx)
  exact ⟨⟨x, hxC⟩, hx, rfl⟩

/-- The closed relative subgraph has the same area in the cut and in the
embedded Fermi cylinder. -/
theorem real_area_parallel (hC : Invariant Γ C) (hc : IsClosed C)
    (R : ℝ) (hLow : B.lower ≤ R) (hUp : R ≤ B.upper) :
    (canonicalArea Γ C).real (B.sector (fun _ => R)) =
      B.length * (Real.sinh R - Real.sinh B.lower) := by
  have hUp' : ∀ θ ∈ Ico (0 : ℝ) 1, R ≤ B.upper := fun _ _ => hUp
  rw [measureReal_def, B.canonicalArea_sector hC hc hUp',
    actual_area_fermiGraphSector Γ B.axis B.length B.lower continuous_const B.length_pos
      (fun _ _ => hLow) (B.injOn.mono (B.domainSector_mono hUp'))]
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]
  exact ENNReal.toReal_ofReal
    (mul_nonneg B.length_pos.le (sub_nonneg.mpr (Real.sinh_le_sinh.mpr hLow)))

/-- Signed area transport of the whole alternating side within one embedded
cylinder of ordered radial graphs. -/
theorem signed_transport (hC : Invariant Γ C) (hc : IsClosed C)
    [IsFiniteMeasure (canonicalArea Γ C)] (n : ℕ)
    (c : ℕ → LiftedCurve) (R : ℕ → ℝ)
    (hGraph : ∀ i, (c i).longitudinal = id)
    (hOrdered : ∀ θ ∈ Ico (0 : ℝ) 1, Monotone (fun i => (c i).radial θ))
    (hLow : ∀ i θ, θ ∈ Icc (0 : ℝ) 1 → B.lower ≤ (c i).radial θ)
    (hUp : ∀ i θ, θ ∈ Ico (0 : ℝ) 1 → (c i).radial θ ≤ B.upper)
    (hOrderedR : Monotone R) (hLowR : ∀ i, B.lower ≤ R i) (hUpR : ∀ i, R i ≤ B.upper) :
    (canonicalArea Γ C).real (alternatingRegion (fun i => B.sector (fun _ => R i)) n) -
      (canonicalArea Γ C).real (alternatingRegion (fun i => B.sector (c i).radial) n) =
      ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - i) *
        (c i).signedSweepArea (fun r => B.length * Real.cosh r) (R i) := by
  rw [alternatingRegion_signed_transport (canonicalArea Γ C)
    (fun i j hij => B.sector_mono (fun θ hθ => hOrdered θ hθ hij))
    (fun i j hij => B.sector_mono (fun _ _ => hOrderedR hij))
    (fun i => B.measurableSet_sector (c i).radial_smooth.continuous (hUp i))
    (fun i => B.measurableSet_sector continuous_const (fun _ _ => hUpR i))]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [measureReal_def, measureReal_def, B.canonicalArea_sector hC hc (fun _ _ => hUpR i),
    B.canonicalArea_sector hC hc (hUp i)]
  exact actual_fermiGraphSector_signed_transport Γ B.axis (c i) (hGraph i) B.length
    B.lower (R i) B.length_pos (hLow i) (hLowR i)
    (B.injOn.mono (B.domainSector_mono (hUp i)))
    (B.injOn.mono (B.domainSector_mono (fun _ _ => hUpR i)))

/-- As all the parallel radii tend to the geodesic, the area of the
alternating side tends to zero for even multiplicity and to the area of one
geodesic sector for odd multiplicity. -/
theorem tendsto_cancel_parallel (hC : Invariant Γ C) (hc : IsClosed C)
    [IsFiniteMeasure (canonicalArea Γ C)] {ι : Type*} {l : Filter ι}
    {R : ι → ℕ → ℝ} (n : ℕ)
    (hOrdered : ∀ t, Monotone (R t))
    (hLow : ∀ t i, B.lower ≤ R t i) (hUp : ∀ t i, R t i ≤ B.upper)
    (hZeroLow : B.lower ≤ 0) (hZeroUp : 0 ≤ B.upper)
    (hLimit : ∀ i < n, Tendsto (fun t => R t i) l (𝓝 0)) :
    Tendsto (fun t => (canonicalArea Γ C).real
      (alternatingRegion (fun i => B.sector (fun _ => R t i)) n)) l
      (𝓝 ((canonicalArea Γ C).real
        (if n % 2 = 0 then ∅ else B.sector (fun _ => 0)))) := by
  rw [← alternatingRegion_constant]
  apply tendsto_measureReal_alternatingRegion (canonicalArea Γ C)
    (fun t i j hij => B.sector_mono (fun _ _ => hOrdered t hij))
    (fun _ _ _ => Subset.rfl)
    (fun t i => B.measurableSet_sector continuous_const (fun _ _ => hUp t i))
    (fun _ => B.measurableSet_sector continuous_const (fun _ _ => hZeroUp))
  intro i hi
  have hArea t := B.real_area_parallel hC hc (R t i) (hLow t i) (hUp t i)
  simp_rw [hArea]
  rw [B.real_area_parallel hC hc 0 hZeroLow hZeroUp]
  exact tendsto_const_nhds.mul
    (((Real.continuous_sinh.continuousAt (x := 0)).tendsto.comp (hLimit i hi)).sub
      tendsto_const_nhds)


/-- The part of the interface side inside a band of ordered graphs. The
two phases correspond to the two colors of its outermost annular piece. -/
def side (opposite : Bool) (radial : ℕ → ℝ → ℝ) (n : ℕ) : Set (Space Γ C) :=
  if opposite then
    B.sector (fun _ => B.upper) \ alternatingRegion (fun i => B.sector (radial i)) n
  else
    alternatingRegion (fun i => B.sector (radial i)) n

private theorem alternating_sector_subset {radial : ℕ → ℝ → ℝ}
    (hUp : ∀ i θ, θ ∈ Ico (0 : ℝ) 1 → radial i θ ≤ B.upper) (n : ℕ) :
    alternatingRegion (fun i => B.sector (radial i)) n ⊆ B.sector (fun _ => B.upper) := by
  cases n with
  | zero => exact empty_subset _
  | succ n => exact sdiff_subset.trans (B.sector_mono (hUp n))

theorem side_subset (opposite : Bool) {radial : ℕ → ℝ → ℝ}
    (hUp : ∀ i θ, θ ∈ Ico (0 : ℝ) 1 → radial i θ ≤ B.upper) (n : ℕ) :
    B.side opposite radial n ⊆ B.sector (fun _ => B.upper) := by
  cases opposite
  · exact B.alternating_sector_subset hUp n
  · exact sdiff_subset

theorem measurableSet_side (opposite : Bool) {radial : ℕ → ℝ → ℝ}
    (hCont : ∀ i, Continuous (radial i))
    (hUp : ∀ i θ, θ ∈ Ico (0 : ℝ) 1 → radial i θ ≤ B.upper) (n : ℕ) :
    MeasurableSet (B.side opposite radial n) := by
  have hMeas := measurableSet_alternatingRegion
    (fun i => B.measurableSet_sector (hCont i) (hUp i)) n
  cases opposite
  · exact hMeas
  · exact (B.measurableSet_sector continuous_const (fun _ _ => le_rfl)).diff hMeas

/-- The two phases reverse the signed change. This identity is for relative
area on the cut itself. -/
theorem signed_transport_side (hC : Invariant Γ C) (hc : IsClosed C)
    [IsFiniteMeasure (canonicalArea Γ C)] (opposite : Bool) (n : ℕ)
    (c : ℕ → LiftedCurve)
    (hGraph : ∀ i, (c i).longitudinal = id)
    (hOrdered : ∀ θ ∈ Ico (0 : ℝ) 1, Monotone (fun i => (c i).radial θ))
    (hLow : ∀ i θ, θ ∈ Icc (0 : ℝ) 1 → B.lower ≤ (c i).radial θ)
    (hUp : ∀ i θ, θ ∈ Ico (0 : ℝ) 1 → (c i).radial θ ≤ B.upper)
    (hZeroLow : B.lower ≤ 0) (hZeroUp : 0 ≤ B.upper) :
    (canonicalArea Γ C).real (B.side opposite (fun _ _ => 0) n) -
      (canonicalArea Γ C).real (B.side opposite (fun i => (c i).radial) n) =
      (if opposite then -1 else 1) *
        ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - i) *
          (c i).signedSweepArea (fun r => B.length * Real.cosh r) 0 := by
  have hSigned := B.signed_transport hC hc n c (fun _ => 0) hGraph hOrdered hLow hUp
    (fun _ _ _ => le_rfl) (fun _ => hZeroLow) (fun _ => hZeroUp)
  cases opposite
  · simpa only [side, Bool.false_eq_true, ite_false, one_mul] using hSigned
  · simp only [side, ite_true, neg_one_mul]
    rw [measureReal_sdiff
      (B.alternating_sector_subset (fun _ _ _ => hZeroUp) n)
      (measurableSet_alternatingRegion
        (fun _ => B.measurableSet_sector continuous_const (fun _ _ => hZeroUp)) n),
      measureReal_sdiff (B.alternating_sector_subset hUp n)
        (measurableSet_alternatingRegion
          (fun i => B.measurableSet_sector (c i).radial_smooth.continuous (hUp i)) n)]
    linarith

end FermiParallelBand

/-- Area inequality of (M.2) for a side given by a fixed outside region and
ordered radial-graph interfaces in disjoint embedded bands. Each band
retains its single zero-radius sector exactly when the multiplicity is odd,
with the phase determined by the original side. -/
theorem smaller_side_area_after_parallel_cancellation (hC : Invariant Γ C) (hc : IsClosed C)
    [IsFiniteMeasure (canonicalArea Γ C)] {ι : Type*}
    (bands : Finset ι) (B : ι → FermiParallelBand Γ C) (n : ι → ℕ) (opposite : ι → Bool)
    (c : ι → ℕ → LiftedCurve) (outside : Set (Space Γ C))
    (hBands : Set.PairwiseDisjoint (↑bands) (fun j => (B j).sector (fun _ => (B j).upper)))
    (hOutside : ∀ j ∈ bands, Disjoint outside ((B j).sector (fun _ => (B j).upper)))
    (hGraph : ∀ j i, (c j i).longitudinal = id)
    (hOrdered : ∀ j θ, θ ∈ Ico (0 : ℝ) 1 → Monotone (fun i => (c j i).radial θ))
    (hLow : ∀ j i θ, θ ∈ Icc (0 : ℝ) 1 → (B j).lower ≤ (c j i).radial θ)
    (hUp : ∀ j i θ, θ ∈ Ico (0 : ℝ) 1 → (c j i).radial θ ≤ (B j).upper)
    (hZeroLow : ∀ j, (B j).lower ≤ 0) (hZeroUp : ∀ j, 0 ≤ (B j).upper) :
    let μ := canonicalArea Γ C
    let old := μ.real
      (outside ∪ ⋃ j ∈ bands, (B j).side (opposite j) (fun i => (c j i).radial) (n j))
    let new := μ.real (outside ∪ ⋃ j ∈ bands, (B j).side (opposite j) (fun _ _ => 0) (n j))
    min old (μ.real univ - old) -
        (∑ j ∈ bands, ∑ i ∈ Finset.range (n j),
          ∫ θ in (0 : ℝ)..1, (c j i).fermiSpeed (B j).length θ) ≤
      min new (μ.real univ - new) := by
  dsimp only
  apply smaller_side_area_after_transport
  have hTransport := signed_transport_disjoint_patches (canonicalArea Γ C) bands
    (old := fun j => (B j).side (opposite j) (fun i => (c j i).radial) (n j))
    (new := fun j => (B j).side (opposite j) (fun _ _ => 0) (n j)) hBands hOutside
    (fun j _ => (B j).side_subset (opposite j) (hUp j) (n j))
    (fun j _ => (B j).side_subset (opposite j) (fun _ _ _ => hZeroUp j) (n j))
    (fun j _ => (B j).measurableSet_side (opposite j)
      (fun i => (c j i).radial_smooth.continuous) (hUp j) (n j))
    (fun j _ => (B j).measurableSet_side (opposite j)
      (fun _ => continuous_const) (fun _ _ _ => hZeroUp j) (n j))
  rw [hTransport]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [(B j).signed_transport_side hC hc (opposite j) (n j) (c j) (hGraph j) (hOrdered j)
    (hLow j) (hUp j) (hZeroLow j) (hZeroUp j), abs_mul]
  have hPhase : |(if opposite j then -1 else 1 : ℝ)| = 1 := by
    cases opposite j <;> simp
  rw [hPhase, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  simpa [fermiPrimitiveCoefficient] using
    (c j i).abs_fermi_signedSweepArea_le (B j).length 0

end WP.Spectral.RelativeGeodesic
