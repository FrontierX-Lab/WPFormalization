import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Topology.Compactness.Lindelof

/-! Actual hyperbolic developing charts with locally constant Möbius
transitions determine one Borel area measure on the covered surface. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set MeasureTheory TopologicalSpace
open scoped UpperHalfPlane MatrixGroups Pointwise

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The actual area of a developing chart is its hyperbolic target
volume, transported by the genuine inverse on the open target. -/
def actualWPHyperbolicDevelopingVolume (e : OpenPartialHomeomorph X ℍ) : Measure X :=
  ((volume : Measure ℍ).restrict e.target).map e.symm

theorem actualWPHyperbolicDevelopingVolume_apply (e : OpenPartialHomeomorph X ℍ)
    {B : Set X} (hB : MeasurableSet B) :
    actualWPHyperbolicDevelopingVolume e B = (volume : Measure ℍ) (e '' (B ∩ e.source)) := by
  have hm : AEMeasurable (e.symm : ℍ → X) ((volume : Measure ℍ).restrict e.target) :=
    aemeasurable_restrict_of_measurable_subtype e.open_target.measurableSet
      (continuousOn_iff_continuous_domRestrict.mp e.symm.continuousOn).measurable
  rw [actualWPHyperbolicDevelopingVolume, Measure.map_apply_of_aemeasurable hm hB,
    Measure.restrict_apply' e.open_target.measurableSet]
  congr 1
  ext y
  constructor
  · rintro ⟨hy, hyt⟩
    exact ⟨e.symm y, ⟨hy, e.map_target hyt⟩, e.right_inv hyt⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨show e.symm (e x) ∈ B by rw [e.left_inv hx.2]; exact hx.1, e.map_source hx.2⟩

theorem actualWPHyperbolicDevelopingVolume_restrict_source (e : OpenPartialHomeomorph X ℍ) :
    (actualWPHyperbolicDevelopingVolume e).restrict e.source =
      actualWPHyperbolicDevelopingVolume e := by
  ext B hB
  rw [Measure.restrict_apply hB,
    actualWPHyperbolicDevelopingVolume_apply e (hB.inter e.open_source.measurableSet),
    actualWPHyperbolicDevelopingVolume_apply e hB, inter_assoc, inter_self]

/-- One fixed actual transition gives equality of the two chart volumes
on every measurable part of the indicated overlap. -/
theorem actualWPHyperbolicDevelopingVolume_restrict_eq_of_smul
    (e e' : OpenPartialHomeomorph X ℍ) {U : Set X} (hU : MeasurableSet U)
    (hSub : U ⊆ e.source ∩ e'.source) (g : SL(2, ℝ)) (hg : ∀ x ∈ U, e' x = g • e x) :
    (actualWPHyperbolicDevelopingVolume e).restrict U =
      (actualWPHyperbolicDevelopingVolume e').restrict U := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
    actualWPHyperbolicDevelopingVolume_apply e (hB.inter hU),
    actualWPHyperbolicDevelopingVolume_apply e' (hB.inter hU)]
  have h₀ : B ∩ U ⊆ e.source := fun _ hx => (hSub hx.2).1
  have h₁ : B ∩ U ⊆ e'.source := fun _ hx => (hSub hx.2).2
  rw [inter_eq_left.mpr h₀, inter_eq_left.mpr h₁]
  let G := Matrix.SpecialLinearGroup.mapGL ℝ g
  have hImage : e' '' (B ∩ U) = G • (e '' (B ∩ U)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, (hg x hx.2).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, hg x hx.2⟩
  rw [hImage, measure_smul]

variable [SecondCountableTopology X]

/-- Locally constant Möbius transitions give the same measure on the
whole overlap, even if it has many components. -/
theorem actualWPHyperbolicDevelopingVolume_restrict_overlap
    (e e' : OpenPartialHomeomorph X ℍ)
    (h : ∀ x ∈ e.source ∩ e'.source, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      U ⊆ e.source ∩ e'.source ∧ ∃ g : SL(2, ℝ), ∀ y ∈ U, e' y = g • e y) :
    (actualWPHyperbolicDevelopingVolume e).restrict (e.source ∩ e'.source) =
      (actualWPHyperbolicDevelopingVolume e').restrict (e.source ∩ e'.source) := by
  let V := e.source ∩ e'.source
  choose U hOpen hMem hSub g hg using fun x : V => h x.val x.property
  obtain ⟨T, hT, hCover⟩ := isOpen_iUnion_countable U hOpen
  have hV : (⋃ x : V, U x) = V := by
    apply subset_antisymm
    · exact iUnion_subset hSub
    · exact fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hMem ⟨x, hx⟩⟩
  have hUnion : (⋃ i ∈ T, U i) = V := hCover.trans hV
  have hEq : (actualWPHyperbolicDevelopingVolume e).restrict (⋃ i ∈ T, U i) =
      (actualWPHyperbolicDevelopingVolume e').restrict (⋃ i ∈ T, U i) :=
    (Measure.restrict_biUnion_congr hT).mpr fun x _ =>
      actualWPHyperbolicDevelopingVolume_restrict_eq_of_smul e e'
        (hOpen x).measurableSet (hSub x) (g x) (hg x)
  simpa only [hUnion] using hEq

/-- The exact hyperbolic measure of the original covered surface is
determined by its actual developing atlas. -/
theorem existsUnique_actualWPHyperbolicDevelopingAtlasVolume
    {J : Type*} [Nonempty J] (e : J → OpenPartialHomeomorph X ℍ)
    (hCover : (⋃ i, (e i).source) = univ)
    (hTrans : ∀ i j, ∀ x ∈ (e i).source ∩ (e j).source,
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ (e i).source ∩ (e j).source ∧
        ∃ g : SL(2, ℝ), ∀ y ∈ U, e j y = g • e i y) :
    ∃! μ : Measure X, ∀ i, μ.restrict (e i).source = actualWPHyperbolicDevelopingVolume (e i) := by
  let V (i : J) := (e i).source
  let m (i : J) := actualWPHyperbolicDevelopingVolume (e i)
  have hV (i : J) : IsOpen (V i) := (e i).open_source
  have hM (i : J) : (m i).restrict (V i) = m i :=
    actualWPHyperbolicDevelopingVolume_restrict_source (e i)
  have hMM (i j : J) : (m i).restrict (V i ∩ V j) = (m j).restrict (V i ∩ V j) :=
    actualWPHyperbolicDevelopingVolume_restrict_overlap (e i) (e j) (hTrans i j)
  obtain ⟨f, hf⟩ := isLindelof_univ.indexed_countable_subcover V hV (hCover.ge)
  let W (n : ℕ) := V (f n)
  let D := disjointed W
  have hAll : (⋃ n, W n) = univ := subset_antisymm (subset_univ _) hf
  have hD : (⋃ n, D n) = univ := iUnion_disjointed.trans hAll
  have hmD (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (fun n => (hV (f n)).measurableSet) n
  let μ := Measure.sum fun n => (m (f n)).restrict (D n)
  have hAt (i : J) : μ.restrict (V i) = m i := by
    have hSplit (n : ℕ) : ((m (f n)).restrict (D n)).restrict (V i) = (m i).restrict (D n) := by
      have hSub : V i ∩ D n ⊆ V (f n) ∩ V i :=
        fun _ hy => ⟨disjointed_subset W n hy.2, hy.1⟩
      calc
        _ = (m (f n)).restrict (V i ∩ D n) := Measure.restrict_restrict (hV i).measurableSet
        _ = ((m (f n)).restrict (V (f n) ∩ V i)).restrict (V i ∩ D n) :=
          (Measure.restrict_restrict_of_subset hSub).symm
        _ = ((m i).restrict (V (f n) ∩ V i)).restrict (V i ∩ D n) := by rw [hMM (f n) i]
        _ = (m i).restrict (V i ∩ D n) := Measure.restrict_restrict_of_subset hSub
        _ = ((m i).restrict (V i)).restrict (D n) := by
          rw [Measure.restrict_restrict (hmD n), inter_comm]
        _ = (m i).restrict (D n) := by rw [hM i]
    calc
      _ = Measure.sum (fun n => ((m (f n)).restrict (D n)).restrict (V i)) :=
        Measure.restrict_sum _ (hV i).measurableSet
      _ = Measure.sum (fun n => (m i).restrict (D n)) := congrArg Measure.sum (funext hSplit)
      _ = m i := by
        have h := Measure.restrict_iUnion (μ := m i) (disjoint_disjointed W) hmD
        rw [hD, Measure.restrict_univ] at h
        exact h.symm
  refine ⟨μ, hAt, fun ν hν => Measure.ext_of_iUnion_eq_univ hAll ?_⟩
  exact fun n => (hν (f n)).trans (hAt (f n)).symm

end WP.V5.GenuineChildCut
