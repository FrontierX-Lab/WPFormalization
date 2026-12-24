import Papers.WP.Proof.Topology.PrimitiveIntegralTorusSlopes
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Group.Basic

/-! Primitive slope models can avoid a specified point, and translation
corrects a whole ambient torus isotopy to fix the same point. -/

noncomputable section
set_option autoImplicit false

open Set Function

namespace WP.Topology

private def slopeNormal (u : PrimitiveIntegralSlope) (p : IntegralSlopeTorus) : UnitAddCircle :=
  u.val.1 • p.2 - u.val.2 • p.1

private theorem slopeNormal_surjective (u : PrimitiveIntegralSlope) :
    Surjective (slopeNormal u) := by
  obtain ⟨a,b,hab⟩ := u.property
  intro z
  refine ⟨((-b) • z,a • z),?_⟩
  calc
    _ = (a*u.val.1+b*u.val.2) • z := by unfold slopeNormal; module
    _ = z := by rw [hab,one_smul]

private theorem slopeNormal_torusCircle (u : PrimitiveIntegralSlope) (p : IntegralSlopeTorus)
    (s : UnitAddCircle) : slopeNormal u (u.torusCircle p s) = slopeNormal u p := by
  unfold slopeNormal PrimitiveIntegralSlope.torusCircle
  change u.val.1 • (p.2+u.val.2 • s)-u.val.2 • (p.1+u.val.1 • s) = _
  module

/-- Each primitive affine circle can be chosen away from a fixed point of
the literal parameter torus. -/
theorem PrimitiveIntegralSlope.exists_torusCircle_avoiding_point (u : PrimitiveIntegralSlope)
    (m : IntegralSlopeTorus) :
    ∃ p : IntegralSlopeTorus, ∀ s, u.torusCircle p s ≠ m := by
  have hHalf : ((1/2 : ℝ) : UnitAddCircle) ≠ 0 := by
    intro h
    have hz := (AddCircle.coe_eq_zero_iff_of_mem_Ico
      (show (1/2 : ℝ) ∈ Ico 0 1 by norm_num)).mp h
    norm_num at hz
  let : Nontrivial UnitAddCircle := nontrivial_of_ne _ _ hHalf
  obtain ⟨y,hy⟩ := exists_ne (slopeNormal u m)
  obtain ⟨p,hp⟩ := slopeNormal_surjective u y
  refine ⟨p,fun s h => hy ?_⟩
  rw [← hp, ← slopeNormal_torusCircle u p s, h]

/-- The actual model slope circles can be embedded in the same punctured
torus, with the same single intersection for each adjacent pair. -/
theorem exists_punctured_torus_slope_circle_system (m : IntegralSlopeTorus) :
    ∃ f : PrimitiveIntegralSlope → UnitAddCircle → {p : IntegralSlopeTorus // p ≠ m},
      (∀ u, Continuous (f u) ∧ Injective (f u)) ∧
      ∀ u v, u.Adjacent v → ∃ p, range (f u) ∩ range (f v) = {p} := by
  choose p hp using fun u : PrimitiveIntegralSlope => u.exists_torusCircle_avoiding_point m
  let f (u : PrimitiveIntegralSlope) (s : UnitAddCircle) : {p : IntegralSlopeTorus // p ≠ m} :=
    ⟨u.torusCircle (p u) s,hp u s⟩
  refine ⟨f,fun u => ⟨(u.torusCircle_continuous _).subtype_mk _,fun s t h =>
    (u.torusCircle_injective _) (congrArg Subtype.val h)⟩,?_⟩
  intro u v huv
  obtain ⟨x,hx⟩ := PrimitiveIntegralSlope.torusCircle_adjacent_intersection huv (p u) (p v)
  have hAt : x ∈ range (u.torusCircle (p u)) ∩ range (v.torusCircle (p v)) := by
    rw [hx]
    exact mem_singleton x
  obtain ⟨s,hs⟩ := hAt.1
  obtain ⟨t,ht⟩ := hAt.2
  let X : {p : IntegralSlopeTorus // p ≠ m} := ⟨x, hs ▸ hp u s⟩
  refine ⟨X,?_⟩
  ext x'
  constructor
  · rintro ⟨⟨a,rfl⟩,b,hb⟩
    have hOn : (f u a).val ∈ range (u.torusCircle (p u)) ∩ range (v.torusCircle (p v)) :=
      ⟨mem_range_self _,b,congrArg Subtype.val hb⟩
    rw [hx] at hOn
    exact mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp hOn))
  · intro h
    obtain rfl := mem_singleton_iff.mp h
    exact ⟨⟨s,Subtype.ext hs⟩,t,Subtype.ext ht⟩

/-- A slope circle and its image under inversion can be made disjoint
by choosing a transverse affine offset away from the two-torsion values. -/
theorem PrimitiveIntegralSlope.exists_torusCircle_disjoint_negative (u : PrimitiveIntegralSlope) :
    ∃ p : IntegralSlopeTorus,
      Disjoint (range (u.torusCircle p)) (Neg.neg '' range (u.torusCircle p)) := by
  let y : UnitAddCircle := ((1/3 : ℝ) : UnitAddCircle)
  have hDistinct : y ≠ -y := by
    intro h
    have hz : y+y = 0 := by
      calc
        _ = -y+y := congrArg (fun z => z+y) h
        _ = 0 := neg_add_cancel _
    change ((1/3 : ℝ) : UnitAddCircle) + ((1/3 : ℝ) : UnitAddCircle) = 0 at hz
    have hm : (1/3 : ℝ) + (1/3 : ℝ) = (2/3 : ℝ) := by ring
    rw [← QuotientAddGroup.mk_add,hm] at hz
    have hImpossible := (AddCircle.coe_eq_zero_iff_of_mem_Ico
      (show (2/3 : ℝ) ∈ Ico 0 1 by norm_num)).mp hz
    norm_num at hImpossible
  obtain ⟨p,hp⟩ := slopeNormal_surjective u y
  refine ⟨p,disjoint_left.mpr ?_⟩
  rintro _ ⟨s,rfl⟩ ⟨_,⟨t,rfl⟩,he⟩
  have hn : slopeNormal u (-u.torusCircle p t) = -slopeNormal u (u.torusCircle p t) := by
    unfold slopeNormal
    change u.val.1 • (-(u.torusCircle p t).2)-u.val.2 • (-(u.torusCircle p t).1) = _
    module
  have hSame := congrArg (slopeNormal u) he
  rw [hn,slopeNormal_torusCircle,slopeNormal_torusCircle,hp] at hSame
  exact hDistinct hSame.symm

/-- An ambient torus isotopy untwists a moving puncture by translating
back by its exact displacement, retaining continuous inverse maps. -/
theorem torus_isotopy_correct_to_fix_point
    (m : IntegralSlopeTorus) (H : unitInterval → IntegralSlopeTorus ≃ₜ IntegralSlopeTorus)
    (hStart : H 0 = Homeomorph.refl _)
    (hC : Continuous (fun z : unitInterval × IntegralSlopeTorus => H z.1 z.2))
    (hCI : Continuous (fun z : unitInterval × IntegralSlopeTorus => (H z.1).symm z.2)) :
    ∃ J : unitInterval → IntegralSlopeTorus ≃ₜ IntegralSlopeTorus,
      J 0 = Homeomorph.refl _ ∧
      Continuous (fun z : unitInterval × IntegralSlopeTorus => J z.1 z.2) ∧
      Continuous (fun z : unitInterval × IntegralSlopeTorus => (J z.1).symm z.2) ∧
      (∀ t, J t m = m) ∧ ∀ t z, J t z = (m-H t m) + H t z := by
  let u (t : unitInterval) := m - H t m
  let J (t : unitInterval) := (H t).trans (Homeomorph.addLeft (u t))
  have hu : Continuous u := continuous_const.sub (hC.comp (continuous_id.prodMk continuous_const))
  refine ⟨J,?_,(hu.comp continuous_fst).add hC,?_,fun t => ?_,fun _ _ => rfl⟩
  · apply Homeomorph.ext
    intro z
    change (m-H 0 m) + H 0 z = z
    rw [hStart]
    simp
  · change Continuous (fun z : unitInterval × IntegralSlopeTorus => (H z.1).symm (-(u z.1) + z.2))
    exact hCI.comp (continuous_fst.prodMk ((hu.comp continuous_fst).neg.add continuous_snd))
  · change (m-H t m) + H t m = m
    exact sub_add_cancel _ _

end WP.Topology
