import Papers.WP.Proof.Critical.ShortConfigurationBoundaryCycles
import Papers.WP.Proof.Critical.ShortConfigurationRecordingLoopHomotopy
import Papers.WP.Proof.Topology.FiniteCyclicInterval
import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops
import Papers.WP.Proof.Geometry.HyperbolicSimpleRepresentativeInvariant

/-! The floor of an actual two-dart boundary walk is exactly the
concatenation of its two literal original geodesic arcs. -/

noncomputable section
set_option autoImplicit false

open scoped unitInterval UpperHalfPlane MatrixGroups
open Set Function unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.External.ShortLoopStraighteningGeometry

/-- The ordinary actual two-dart boundary cycle uses its first literal
dart on the first half of the period and its second dart on the second. -/
theorem actual_two_dart_boundary_floor_eq_path_trans
    {X : Type*} [MetricSpace X] (N : EmbeddedNetwork.{_, 0} X) (R : NetworkRotation N)
    (c : R.BoundaryCycle N) (hSize : (R.cycleDarts N c).card = 2)
    {x y : X} (P : Path x y) (Q : Path y x)
    (hFirst : ∀ r : I, dartPoint N ((cycleDartEquiv N R c ⟨0,by omega⟩).val,r) = P r)
    (hSecond : ∀ r : I, dartPoint N ((cycleDartEquiv N R c ⟨1,by omega⟩).val,r) = Q r) :
    (ClosedLoop.postcompose (cycleClosedLoop N R WP.Topology.FiniteCyclicInterval.classics c)
      (boundaryWalk N R)).map = (P.trans Q).toContinuousMap := by
  let C := WP.Topology.FiniteCyclicInterval.classics
  let W := cycleClosedLoop N R C c
  let j₀ : Fin (R.cycleDarts N c).card := ⟨0,by omega⟩
  let j₁ : Fin (R.cycleDarts N c).card := ⟨1,by omega⟩
  ext t
  change boundaryWalk N R (W.map t) = (P.trans Q) t
  by_cases ht : t.val ≤ 1 / 2
  · let r : I := ⟨2 * t.val,(mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1,ht⟩⟩
    have hPhase : cycleSegmentParameter N R c j₀ r = t := by
      apply Subtype.ext
      change ((j₀.val : ℝ) + r.val) / ((R.cycleDarts N c).card : ℝ) = t.val
      norm_num [j₀,r,hSize]
    calc
      boundaryWalk N R (W.map t) = dartPoint N ((cycleDartEquiv N R c j₀).val,r) := by
        rw [← hPhase]
        change boundaryWalk N R
          ((cycleClosedLoop N R C c).map (cycleSegmentParameter N R c j₀ r)) = _
        rw [cycleClosedLoop_segment]
        rfl
      _ = P r := hFirst r
      _ = (P.trans Q) t := by rw [Path.trans_apply,dite_eq_left ht]
  · let r : I := ⟨2 * t.val - 1,two_mul_sub_one_mem_iff.2
      ⟨(lt_of_not_ge ht).le,t.property.2⟩⟩
    have hPhase : cycleSegmentParameter N R c j₁ r = t := by
      apply Subtype.ext
      change ((j₁.val : ℝ) + r.val) / ((R.cycleDarts N c).card : ℝ) = t.val
      norm_num [j₁,r,hSize]
    calc
      boundaryWalk N R (W.map t) = dartPoint N ((cycleDartEquiv N R c j₁).val,r) := by
        rw [← hPhase]
        change boundaryWalk N R
          ((cycleClosedLoop N R C c).map (cycleSegmentParameter N R c j₁ r)) = _
        rw [cycleClosedLoop_segment]
        rfl
      _ = Q r := hSecond r
      _ = (P.trans Q) t := by rw [Path.trans_apply,dite_eq_right ht]

/-- An essential actual two-dart frontier forces hyperbolicity of the
literal closing deck of its concatenated floor paths, in the same quotient. -/
theorem actual_two_dart_frontier_reads_literal_closing_deck
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (WP.Geometry.HyperbolicModel.OrbitSurface Γ))
    (D : WP.External.ShortRegularNeighborhoodGeometry.NeighborhoodData N)
    (c : D.rotation.BoundaryCycle N) (hSize : (D.rotation.cycleDarts N c).card = 2)
    {x y : WP.Geometry.HyperbolicModel.OrbitSurface Γ} (P : Path x y) (Q : Path y x)
    (hFirst : ∀ r : I, dartPoint N ((cycleDartEquiv N D.rotation c ⟨0,by omega⟩).val,r) = P r)
    (hSecond : ∀ r : I, dartPoint N ((cycleDartEquiv N D.rotation c ⟨1,by omega⟩).val,r) = Q r)
    (F : C(I, ℍ)) (d : Γ) (hEnd : F 1 = (d : SL(2, ℝ)) • F 0)
    (hFloor : ∀ r, WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ (F r) = (P.trans Q) r)
    (hPos : ClosedLoop.PositiveHomotopyLength (NeighborhoodData.frontierLoop N D
      (cycleClosedLoop N D.rotation WP.Topology.FiniteCyclicInterval.classics c))) :
    (NeighborhoodData.frontierLoop N D
      (cycleClosedLoop N D.rotation WP.Topology.FiniteCyclicInterval.classics c)).FreelyHomotopic
      (WP.Geometry.HyperbolicModel.SubgroupLoops.projectedLoop Γ F d hEnd) ∧
    2 < |Matrix.trace (d : SL(2, ℝ)).val| := by
  let C := WP.Topology.FiniteCyclicInterval.classics
  let W := cycleClosedLoop N D.rotation C c
  let f := WP.Geometry.HyperbolicModel.SubgroupLoops.projectedLoop Γ F d hEnd
  have hMap : (NeighborhoodData.walkLoop N D W).map = (P.trans Q).toContinuousMap :=
    actual_two_dart_boundary_floor_eq_path_trans N D.rotation c hSize P Q hFirst hSecond
  have hEq : NeighborhoodData.walkLoop N D W = f := by
    apply ClosedLoop.ext_map
    rw [hMap]
    ext t
    exact (hFloor t).symm
  have hFree := NeighborhoodData.frontier_homotopic_walk N D W
  rw [hEq] at hFree
  have hPositive := WP.Geometry.HyperbolicModel.FreeLoops.positiveHomotopyLength_of_unorientedFreelyHomotopic
    _ f hPos (Or.inl hFree)
  exact ⟨hFree,WP.Geometry.HyperbolicModel.FreeLoops.hyperbolic_of_positiveHomotopyLength
    Γ f hPositive F rfl d hEnd⟩

end WP.V5.Stage1.GeodesicNeighborhood
