import Papers.WP.Proof.Local.OriginalPortRotation

/-! A genuine cyclic leaf rotation preserves every signed difference between contour darts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.CyclicReroot
open Common HeadBlob VertexRoot FiniteForestCoding
open WP.V5.Brownian.BC.Geometry

theorem successor_vertexPortTrace (s : Shape) (x : Coordinates s) (hx : StrictAdmissible 0 s x) :
    ∃ c : ℝ, ∀ v j, vertexPortTrace (successorShape s) (successorCoordinates s x)
      (successorVertexIndexEquiv s v) (successorPortEquiv s v j) =
        vertexPortTrace s x v j - c := by
  have hnil : StrictAdmissible 0 .nil WP.V5.BC.emptyCoordinates := ⟨le_rfl,Real.pi_pos⟩
  have hsplice : rootOpposite s x + rootOpposite .nil WP.V5.BC.emptyCoordinates < Real.pi := by
    simpa only [rootOpposite_nil, add_zero] using free_rootOpposite_lt_pi s x hx
  obtain ⟨c,hc⟩ := swing_gluedTrace s .nil x WP.V5.BC.emptyCoordinates hx hnil hsplice
  refine ⟨c,fun v j => ?_⟩
  rw [← recursiveVertex_eq_fixed,← recursivePort_eq_fixed]
  cases v with
  | inl i => exact hc (.inr i) j
  | inr i => exact hc (.inl i) j

theorem after_vertexPortTrace (s : Shape) (x : Coordinates s) (hx : StrictAdmissible 0 s x)
    (k : ℕ) :
    StrictAdmissible 0 (afterLeafSuccessors s k) (afterLeafSuccessorsCoordinates s k x) ∧
    ∃ c : ℝ, ∀ v j, vertexPortTrace (afterLeafSuccessors s k) (afterLeafSuccessorsCoordinates s k x)
      (afterLeafSuccessorsVertices s k v) (afterLeafSuccessorsPorts s k v j) =
        vertexPortTrace s x v j - c := by
  induction k with
  | zero => exact ⟨hx,0,fun v j => (sub_zero _).symm⟩
  | succ k ih =>
    obtain ⟨ht,c,hc⟩ := ih
    obtain ⟨b,hb⟩ := successor_vertexPortTrace _ _ ht
    refine ⟨successorCoordinates_free _ _ 0 ht,c + b,fun v j => ?_⟩
    exact (hb (afterLeafSuccessorsVertices s k v) (afterLeafSuccessorsPorts s k v j)).trans
      ((congrArg (· - b) (hc v j)).trans (sub_sub _ _ _))

def physicalDartTrace (t : FiniteTree) (i : PhysicalContourRank t) : ℝ :=
  vertexPortTrace t.1 t.2 (physicalContourIndexedDart t i).1 (physicalContourIndexedDart t i).2

theorem physicalDartTrace_reroot (t : FiniteTree) (ht : StrictAdmissible 0 t.1 t.2)
    (k : ℕ) (r : PhysicalContourRank t)
    (hr : afterLeafSuccessorsVertices t.1 k (physicalContourIndexedDart t r).1 = .inl ())
    (i : PhysicalContourRank (physicalLeafReroot t k)) :
    physicalDartTrace (physicalLeafReroot t k) i =
      physicalDartTrace t (physicalLeafRerootOldRank t k r i) - physicalDartTrace t r := by
  obtain ⟨c,hc⟩ := (after_vertexPortTrace t.1 t.2 ht k).2
  have h := hc (physicalContourIndexedDart t r).1 (physicalContourIndexedDart t r).2
  rw [hr] at h
  have he : physicalDartTrace t r = c := sub_eq_zero.mp h.symm
  rw [he]
  unfold physicalDartTrace
  rw [← physicalLeafReroot_contourDart t k r hr i]
  exact hc _ _

end WP.V5.Brownian.BC.CyclicReroot
