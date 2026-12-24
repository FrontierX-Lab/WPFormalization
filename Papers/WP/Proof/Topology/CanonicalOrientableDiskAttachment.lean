import Papers.WP.Proof.Topology.CanonicalOrientableNativeGraph
import Papers.WP.Proof.Geometry.ActualStandardDiskParameters
import Papers.WP.Proof.Topology.SingleDiskCharacteristicCover
import Papers.WP.Proof.Geometry.SingleTwoCellFiniteCW

/-! The original whole disk attaches to the same actual native graph and actual quotient. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace WP.Topology.CanonicalOrientableEuler

open LeanEval.Topology.ClassificationOfSurfaces
open NormalForm SurfaceCellComplex
open WP.Topology.PartialMatchingClassification
open WP.Topology.CanonicalOrientableBoundary
open WP.Topology.CanonicalOrientableBoundary.UniformMatching
open WP.Topology.StandardPolygonDisk
open Set Metric _root_.Topology

abbrev Plane := Fin 2 → ℝ
abbrev PiDisk := closedBall (0 : Plane) 1

def diskHomeomorph : PiDisk ≃ₜ Complex.ClosedUnitDisc := complexPiDiskHomeomorph.symm

theorem diskHomeomorph_ball (x : PiDisk) :
    (diskHomeomorph x).val ∈ ball (0 : ℂ) 1 ↔ x.val ∈ ball (0 : Plane) 1 := by
  have h := complexPiDiskHomeomorph_ball (diskHomeomorph x)
  simpa only [diskHomeomorph, Homeomorph.apply_symm_apply] using h.symm

theorem diskHomeomorph_sphere (x : PiDisk) :
    (diskHomeomorph x).val ∈ sphere (0 : ℂ) 1 ↔ x.val ∈ sphere (0 : Plane) 1 := by
  have h := complexPiDiskHomeomorph_sphere (diskHomeomorph x)
  simpa only [diskHomeomorph, Homeomorph.apply_symm_apply] using h.symm

/-- Interior points have singleton fibers for the true original quotient map. -/
theorem quotient_interior_injective (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (x y : Complex.ClosedUnitDisc) (hx : ‖x.val‖ < 1)
    (he : Quot.mk (OrientableRel p b) x = Quot.mk _ y) : x = y := by
  have hq : Quot.mk (matching p b).relation x = Quot.mk _ y := by
    apply (matchingBenchmarkHomeomorph p b).injective
    exact he
  rcases (eqvGen_iff_normal (matching p b) (word_pos p b hvalid) x y).mp
      (Quot.eqvGen_exact hq) with h | hr | hc
  · exact h
  · obtain ⟨i, _, t, rfl, _⟩ := hr
    rw [disk_arc_norm] at hx
    exact False.elim (lt_irrefl _ hx)
  · obtain ⟨i, _, _, rfl, _⟩ := hc
    rw [disk_arc_norm] at hx
    exact False.elim (lt_irrefl _ hx)

/-- Skeleton membership is recognized on the same original closed disk point. -/
theorem quotient_mem_skeleton (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (x : Complex.ClosedUnitDisc) :
    Quot.mk (OrientableRel p b) x ∈ skeleton p b ↔ ‖x.val‖ = 1 := by
  constructor
  · rintro ⟨z, hz, he⟩
    by_contra hn
    have hx : ‖x.val‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.property) hn
    have hxz := quotient_interior_injective p b hvalid x z hx he.symm
    exact hn (hxz ▸ hz)
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- On the closed disk this is exactly Quot.mk after the proved Pi/complex disk homeomorphism.
The arbitrary outside value is irrelevant to every characteristic-map obligation. -/
def characteristic (p b : ℕ) (x : Plane) : Model p b := by
  classical
  exact if hx : x ∈ closedBall (0 : Plane) 1 then
    Quot.mk _ (diskHomeomorph ⟨x, hx⟩) else Quot.mk _ (⟨0, by simp⟩ : Complex.ClosedUnitDisc)

theorem characteristic_closed (p b : ℕ) (x : Plane) (hx : x ∈ closedBall (0 : Plane) 1) :
    characteristic p b x = Quot.mk (OrientableRel p b) (diskHomeomorph ⟨x, hx⟩) := by
  classical
  exact dite_eq_left hx

theorem characteristic_continuous (p b : ℕ) :
    ContinuousOn (characteristic p b) (closedBall 0 1) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (fun x : PiDisk => characteristic p b x.val) =
      fun x : PiDisk => Quot.mk (OrientableRel p b) (diskHomeomorph x) := by
    funext x
    exact characteristic_closed p b x.val x.property
  change Continuous (fun x : PiDisk => characteristic p b x.val)
  rw [he]
  exact continuous_quot_mk.comp diskHomeomorph.continuous

theorem characteristic_interior_bijective (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    Set.BijOn (characteristic p b) (ball 0 1) (skeleton p b)ᶜ := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [characteristic_closed p b x (ball_subset_closedBall hx)]
    change ¬Quot.mk _ (diskHomeomorph ⟨x, ball_subset_closedBall hx⟩) ∈ skeleton p b
    rw [quotient_mem_skeleton p b hvalid]
    have hz := (diskHomeomorph_ball ⟨x, ball_subset_closedBall hx⟩).mpr hx
    exact ne_of_lt (mem_ball_zero_iff.mp hz)
  · intro x hx y hy he
    rw [characteristic_closed p b x (ball_subset_closedBall hx),
      characteristic_closed p b y (ball_subset_closedBall hy)] at he
    have hz := (diskHomeomorph_ball ⟨x, ball_subset_closedBall hx⟩).mpr hx
    have hh := quotient_interior_injective p b hvalid _ _ (mem_ball_zero_iff.mp hz) he
    exact congrArg Subtype.val (diskHomeomorph.injective hh)
  · intro q hq
    induction q using Quot.ind with
    | _ z =>
      have hz : ‖z.val‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.property)
        (fun he => hq ((quotient_mem_skeleton p b hvalid z).mpr he))
      let x := diskHomeomorph.symm z
      have hx : x.val ∈ ball 0 1 :=
        (diskHomeomorph_ball x).mp (by
          simpa only [x, Homeomorph.apply_symm_apply] using mem_ball_zero_iff.mpr hz)
      refine ⟨x.val, hx, ?_⟩
      rw [characteristic_closed p b x.val x.property]
      exact congrArg (Quot.mk (OrientableRel p b)) (diskHomeomorph.apply_symm_apply z)

theorem characteristic_boundary (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    Set.MapsTo (characteristic p b) (sphere 0 1) (skeleton p b) := by
  intro x hx
  rw [characteristic_closed p b x (sphere_subset_closedBall hx),
    quotient_mem_skeleton p b hvalid]
  exact mem_sphere_zero_iff_norm.mp
    ((diskHomeomorph_sphere ⟨x, sphere_subset_closedBall hx⟩).mpr hx)

theorem characteristic_covers (p b : ℕ) :
    characteristic p b '' closedBall 0 1 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  induction q using Quot.ind with
  | _ z =>
      refine ⟨(diskHomeomorph.symm z).val, (diskHomeomorph.symm z).property, ?_⟩
      rw [characteristic_closed p b _ (diskHomeomorph.symm z).property]
      exact congrArg (Quot.mk (OrientableRel p b)) (diskHomeomorph.apply_symm_apply z)

/-- The exact same graphData and same whole original disk provide the attachment. -/
def attachment (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    RationalSingleDisk.Attachment (Model p b) (graphData p b hvalid).carrier where
  characteristic := characteristic p b
  continuous := characteristic_continuous p b
  interior_bijective := characteristic_interior_bijective p b hvalid
  boundary_maps := characteristic_boundary p b hvalid
  covers := characteristic_covers p b

private theorem graphCW_cells_finite (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (n : ℕ) :
    Finite ((graphCW p b hvalid).cell n) := by
  rcases n with _ | _ | n
  · change Finite (Vertex b)
    infer_instance
  · change Finite (Edge p b)
    infer_instance
  · change Finite PEmpty
    infer_instance

/-- Absolute finite CW of the same original quotient, constructed from the same native graph. -/
@[instance_reducible]
def absoluteCW (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) : CWComplex (Set.univ : Set (Model p b)) := by
  letI := orientable_quotient_t2 p b hvalid
  let c := attachment p b hvalid
  exact SingleTwoCell.extendOneTwoCell (skeleton p b) (graphCW p b hvalid)
    (graphCW_cells_finite p b hvalid) (graphCW_no_higher p b hvalid)
    c.characteristic c.continuous c.interior_bijective c.boundary_maps c.covers

theorem absoluteCW_finite (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    @RelCWComplex.Finite (Model p b) _ Set.univ ∅
      (@CWComplex.instRelCWComplex _ _ _ (absoluteCW p b hvalid)) := by
  have : T2Space (Model p b) := orientable_quotient_t2 p b hvalid
  let c := attachment p b hvalid
  exact SingleTwoCell.extendOneTwoCell_finite (skeleton p b) (graphCW p b hvalid)
    (graphCW_cells_finite p b hvalid) (graphCW_no_higher p b hvalid)
    c.characteristic c.continuous c.interior_bijective c.boundary_maps c.covers

theorem absoluteCW_card (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    Nat.card ((absoluteCW p b hvalid).cell 0) = b + 1 ∧
      Nat.card ((absoluteCW p b hvalid).cell 1) = 2 * p + 2 * b ∧
      Nat.card ((absoluteCW p b hvalid).cell 2) = 1 := by
  have : T2Space (Model p b) := orientable_quotient_t2 p b hvalid
  let c := attachment p b hvalid
  have he := SingleTwoCell.extendOneTwoCell_card (skeleton p b) (graphCW p b hvalid)
    (graphCW_cells_finite p b hvalid) (graphCW_no_higher p b hvalid)
    c.characteristic c.continuous c.interior_bijective c.boundary_maps c.covers
  refine ⟨?_, ?_, ?_⟩
  · simpa only [show (0 : ℕ) ≠ 2 from by decide, ite_false, add_zero,
      (graphCW_card p b hvalid).1] using he 0
  · simpa only [show (1 : ℕ) ≠ 2 from by decide, ite_false, add_zero,
      (graphCW_card p b hvalid).2] using he 1
  · have hzero : Nat.card ((graphCW p b hvalid).cell 2) = 0 := by
      have : IsEmpty ((graphCW p b hvalid).cell 2) := graphCW_no_higher p b hvalid 2 le_rfl
      exact (Nat.card_eq_zero).mpr (Or.inl inferInstance)
    simpa only [hzero, ite_true, zero_add] using he 2

theorem absoluteCW_no_higher (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (n : ℕ) (hn : 3 ≤ n) : IsEmpty ((absoluteCW p b hvalid).cell n) := by
  have : T2Space (Model p b) := orientable_quotient_t2 p b hvalid
  let c := attachment p b hvalid
  exact SingleTwoCell.extendOneTwoCell_no_higher (skeleton p b) (graphCW p b hvalid)
    (graphCW_cells_finite p b hvalid) (graphCW_no_higher p b hvalid)
    c.characteristic c.continuous c.interior_bijective c.boundary_maps c.covers n hn

/-- The newly adjoined two-cell is the very same actual full-disk characteristic map. -/
theorem absoluteCW_disk_map (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (x : Plane) :
    (absoluteCW p b hvalid).map 2 (Sum.inr ⟨⟨rfl⟩⟩) x = characteristic p b x := rfl

theorem absoluteCW_old_native (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (e : Edge p b) (t : unitInterval) :
    (absoluteCW p b hvalid).map 1 (Sum.inl e) ![2 * (t : ℝ) - 1] = arc p b e t :=
  graphCW_native p b hvalid e t

end WP.Topology.CanonicalOrientableEuler
