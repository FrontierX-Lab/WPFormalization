import Papers.WP.Proof.Geometry.ActualGeodesicShoreSwitch
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Finite
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Periodic
import Papers.WP.Proof.Topology.FinitePeriodicConsecutiveIntervals
import Mathlib.Algebra.Order.ToIntervalMod

/-! The cyclic successor of an actual simple primitive period uses the
same old wall at the next contact, including the original closing deck
element at the wrap-around contact. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.V5.Stage1.FinitePrimitive WP.V5.Stage1.PrimitiveTransport WP.Topology

variable (Δ : Subgroup SL(2, ℝ))

/-- Actual left multiplication takes an original lifted cuff to the
same primitive cuff's left-translated line. -/
theorem original_cutAxisLift_translate (c : Classes.Primitive Δ) (d g : Δ) :
    (fun x : ℍ => d • x) '' axisLift Δ c g = axisLift Δ c (d * g) := by
  unfold axisLift
  rw [image_image]
  simp only [mul_smul]

variable [IsCancelSMul Δ ℍ]

/-- Exact signs are unchanged by the same original deck translation on
the argument and the lifted cuff. -/
theorem original_cutLiftSide_translate (x : ℍ) (c : Classes.Primitive Δ) (d g : Δ) :
    cutLiftSide Δ (d • x) c (d * g) = cutLiftSide Δ x c g := by
  apply decide_eq_decide.mpr
  rw [boundaryAffine_neg_iff,boundaryAffine_neg_iff]
  have he : (liftFrame Δ c (d * g))⁻¹ * (d : SL(2, ℝ)) = (liftFrame Δ c g)⁻¹ := by
    simp only [liftFrame,Subgroup.coe_mul]
    group
  change (((liftFrame Δ c (d * g))⁻¹ : SL(2, ℝ)) • ((d : SL(2, ℝ)) • x)).re < 0 ↔ _
  rw [← mul_smul,he]

variable [DiscreteTopology Δ]

/-- All actual contact phases of an original primitive with one distinct
physical cuff form a finite set in its half-open arclength period. -/
theorem actual_primitive_cut_phases_finite
    (c : Classes.Primitive Δ) (a : PrimitiveAxis (DeckGroup Δ) univ)
    (hDiff : Classes.classOf Δ a ≠ c) :
    ((OrbitSurface.projection Δ ∘ a.axis) ⁻¹' Classes.trace Δ c ∩ Ico 0 a.period).Finite := by
  let v := Classes.representative Δ c
  let π := OrbitSurface.projection Δ
  let f := π ∘ v.axis
  have hv : Classes.classOf Δ v ≠ Classes.classOf Δ a := by
    rw [Classes.class_representative]
    exact hDiff.symm
  apply ((intersectionParameters_finite Δ v a hv).image Prod.fst).subset
  rintro s ⟨hs,hsP⟩
  obtain ⟨x,⟨t,rfl⟩,he⟩ := hs
  let u := toIcoMod v.period_pos 0 t
  have hu : u ∈ Ico 0 v.period := toIcoMod_mem_Ico' v.period_pos t
  have hEq : f u = f t :=
    (rawAxis_projected_periodic Δ v).sub_zsmul_eq (toIcoDiv v.period_pos 0 t)
  refine ⟨(s,u),?_,rfl⟩
  exact ⟨hsP,hu,he.symm.trans hEq.symm⟩

omit [DiscreteTopology Δ] in
/-- At every consecutive contact, the incoming sign is opposite the
outgoing sign at the cyclic successor, with the original closing deck
element applied to the wrap-around old cuff lift. -/
theorem actual_cyclic_cut_end_side_is_opposite
    (c : Classes.Primitive Δ) (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (d : Δ) (hStep : ∀ t, a (t + P) = d • a t)
    {n : ℕ} (p : Fin (n + 1) ↪o ℝ) (g : Fin (n + 1) → Δ) (m : Fin (n + 1) → ℝ)
    (hg : ∀ i, a (p i) ∈ axisLift Δ c (g i))
    (hm : ∀ i, p i < m i ∧ m i < periodicSuccessorTime P p i)
    (hOff : ∀ i, OrbitSurface.projection Δ (a (m i)) ∉ Classes.trace Δ c)
    (i : Fin (n + 1)) :
    let j := finRotate (n + 1) i
    let target := if i = Fin.last n then d * g j else g j
    cutLiftSide Δ (a (m i)) c target = !(cutLiftSide Δ (a (m j)) c (g j)) := by
  have hAvoid (i : Fin (n + 1)) (e : Δ) : a (m i) ∉ axisLift Δ c e := by
    intro h
    exact hOff i ((projection_axisLift Δ c e).subset (mem_image_of_mem _ h))
  let j := finRotate (n + 1) i
  by_cases hi : i = Fin.last n
  · have hTime : periodicSuccessorTime P p i = p j + P := by
      simp only [periodicSuccessorTime,hi,ite_true,j]
    have hEnd : a (p j + P) ∈ axisLift Δ c (d * g j) := by
      rw [hStep,← original_cutAxisLift_translate]
      exact mem_image_of_mem _ (hg j)
    have hM := (hm i).2
    rw [hTime] at hM
    have hOpp := original_geodesic_crossing_switches_cutLiftSide Δ c (d * g j) a ha
      (m i) (p j + P) (m j + P) (m i) hM
      (add_lt_add_left (hm j).1 P) hEnd (hAvoid i _)
    rw [hStep,original_cutLiftSide_translate] at hOpp
    simpa only [hi,ite_true,j] using hOpp
  · have hTime : periodicSuccessorTime P p i = p j := by
      simp only [periodicSuccessorTime,hi,ite_false,add_zero,j]
    have hM := (hm i).2
    rw [hTime] at hM
    have hOpp := original_geodesic_crossing_switches_cutLiftSide Δ c (g j) a ha
      (m i) (p j) (m j) (m i) hM (hm j).1 (hg j) (hAvoid i _)
    simpa only [hi,ite_false,j] using hOpp

end WP.Geometry.HyperbolicModel.FiniteCut
