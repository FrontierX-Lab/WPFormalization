import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.TotalOrbitTopology
import Papers.WP.Proof.Local.BorderedSource.FrickeExhaustion
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrbifoldChartMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrbifoldAtlasOverlap

/-! The original fixed-slice WP measure restricts to each chart of a
varying-length finite-action atlas, with the same subgroup multiplicity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.BoundaryRelabelProposal

section Slice

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))

/-- Marking forgetfulness commutes with the genuine fixed-slice maps. -/
theorem totalForgetMarking_markedSlice (L : LengthFace n Z) (x : BorderedWP.MarkedClass P L.val) :
    totalForgetMarking P Z (markedSlice P L x) =
      moduliSlice P L (BorderedWP.forgetMarking P L.val x) :=
  Quot.inductionOn x (fun _ => rfl)

/-- The actual full re-marking quotient is open on the total marked face. -/
theorem isOpenMap_totalForgetMarking : IsOpenMap (totalForgetMarking P Z) := by
  intro U hU
  let p := Quot.mk (@TotalConjugate R n P Z)
  have hEq : totalForgetMarking P Z '' U = totalModuliProjection P Z '' (p ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, rfl⟩ := Quot.exists_rep y
      exact ⟨a, hy, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨p a, ha, rfl⟩
  rw [hEq]
  exact isOpenMap_totalModuliProjection P Z _ (hU.preimage continuous_quot_mk)

/-- Taking a chart image and restricting to an external-length slice
gives precisely the image of the chart on that same slice. -/
theorem preimage_totalForgetMarking_image_slice (L : LengthFace n Z)
    (U : Set (TotalMarkedClass P Z)) :
    moduliSlice P L ⁻¹' (totalForgetMarking P Z '' U) =
      BorderedWP.forgetMarking P L.val '' (markedSlice P L ⁻¹' U) := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
    obtain ⟨a, rfl⟩ := Quot.exists_rep y
    change totalModuliProjection P Z a = totalModuliProjection P Z
      ⟨(L, ρ.val), ρ.property⟩ at he
    obtain ⟨ha, hOrbit⟩ := (totalModuliProjection_eq_iff P Z _ _).mp he
    rcases a with ⟨⟨K, σ⟩, hσ⟩
    change K = L at ha
    subst K
    let σL : MarkedRepresentation P L.val := ⟨σ, hσ⟩
    refine ⟨toMarkedClass σL, hy, ?_⟩
    change toModuli σL = toModuli ρ
    exact Quot.sound hOrbit
  · rintro ⟨y, hy, rfl⟩
    exact ⟨markedSlice P L y, hy, totalForgetMarking_markedSlice P Z L y⟩

end Slice

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs}

/-- A finite-action chart may use the same finite subgroup throughout
the length face, even when it contains points with smaller stabilizers.
Its fibre restrictions have the actual original WP measure by overlap
uniqueness with the original finite-isotropy charts. -/
theorem actual_fixed_wp_chart_restrict_of_joint_atlas (D : ClassicalBorderedTypeSource S)
    (Z : Set (Fin n))
    (U : ℕ → Set (TotalMarkedClass S.referencePeripheral Z))
    (K : ℕ → Subgroup (MappingClass S.referencePeripheral S.markingGroup))
    (hU : ∀ i, IsOpen (U i)) (hK : ∀ i, Finite (K i))
    (hCover : (⋃ i, totalForgetMarking S.referencePeripheral Z '' U i) = univ)
    (L : LengthFace n Z)
    (hInv : ∀ i (a : K i),
      move S.referencePeripheral L.val (D.family.action L.val L.nonnegative) a.val ''
        (markedSlice S.referencePeripheral L ⁻¹' U i) = markedSlice S.referencePeripheral L ⁻¹' U i)
    (hSep : ∀ i (a : MappingClass S.referencePeripheral S.markingGroup), a ∉ K i →
      Disjoint (move S.referencePeripheral L.val (D.family.action L.val L.nonnegative) a ''
        (markedSlice S.referencePeripheral L ⁻¹' U i))
        (markedSlice S.referencePeripheral L ⁻¹' U i)) :
    let ν := D.family.measure L.val L.nonnegative
    let f := D.family.coordinates L.val L.nonnegative
    let q := BorderedWP.forgetMarking S.referencePeripheral L.val
    ∀ i, ν.restrict (q '' (markedSlice S.referencePeripheral L ⁻¹' U i)) =
      ((Nat.card (K i) : ℝ≥0∞))⁻¹ •
        (((BorderedWP.markedFNMeasure f).restrict
          (markedSlice S.referencePeripheral L ⁻¹' U i)).map q) := by
  intro ν f q
  let P := S.referencePeripheral
  let C := D.family.action L.val L.nonnegative
  let O := D.family.charts L.val L.nonnegative
  let V (i : ℕ) := markedSlice P L ⁻¹' U i
  let : MulAction (MappingClass P S.markingGroup) (BorderedWP.MarkedClass P L.val) := C.action
  let : SecondCountableTopology (BorderedWP.MarkedClass P L.val) :=
    f.chart.isEmbedding.secondCountableTopology
  let : Finite (actualStabilizer P L.val C (O.centre 0)) := O.stabilizer_finite 0
  let : Countable (MappingClass P S.markingGroup) :=
    orbitChart_group_countable C.continuous (O.domain 0) (O.domain_open 0)
      ⟨O.centre 0, O.centre_mem 0⟩ _ (O.invariant 0) (O.separated 0)
  have hVM (i : ℕ) : MeasurableSet (V i) :=
    ((hU i).preimage (continuous_markedSlice P L)).measurableSet
  have hImage (i : ℕ) : MeasurableSet (q '' V i) := by
    rw [← preimage_totalForgetMarking_image_slice P Z L (U i)]
    exact (((isOpenMap_totalForgetMarking P Z) _ (hU i)).measurableSet).preimage
      (measurable_moduliSlice P L)
  have hCov : (⋃ i, q '' V i) = univ := by
    have hSlice (i : ℕ) : q '' V i = moduliSlice P L ⁻¹' (totalForgetMarking P Z '' U i) :=
      (preimage_totalForgetMarking_image_slice P Z L (U i)).symm
    simp_rw [hSlice]
    rw [← preimage_iUnion, show (⋃ i, totalForgetMarking P Z '' U i) = univ from hCover,
      preimage_univ]
  let m := BorderedWP.markedFNMeasure f
  have hq : Measurable q := BorderedWP.measurable_forgetMarking P L.val
  obtain ⟨ν', hν'⟩ := WP.V5.BoundaryRelabelProposal.exists_orbitAtlas_measure m q hq
    C.orbit_fibres O.marked_invariant
    V K hK hVM hImage hInv hSep hCov
  have hEq : ν = ν' := orbitAtlas_measure_unique m q hq C.orbit_fibres O.marked_invariant
    ν ν' O.domain V (fun i => actualStabilizer P L.val C (O.centre i)) K
    O.stabilizer_finite hK (fun i => (O.domain_open i).measurableSet) hVM
    O.image_measurable hImage O.invariant O.separated hInv hSep O.cover hCov O.measure_eq hν'
  rw [hEq]
  exact hν'

end WP.V5.Local.BorderedSource
