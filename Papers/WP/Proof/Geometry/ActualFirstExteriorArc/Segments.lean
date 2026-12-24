import Papers.WP.Proof.Geometry.ActualExteriorArc.Subsegment
import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FirstExteriorArc
open Set Metric WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicDirichlet

lemma isometry_translate_parameter {X : Type*} [PseudoMetricSpace X]
    (a : ℝ → X) (ha : Isometry a) (s : ℝ) : Isometry (fun t : ℝ => a (s+t)) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [ha.dist_eq,Real.dist_eq,Real.dist_eq]
  congr 1
  ring

lemma isometry_reverse_parameter {X : Type*} [PseudoMetricSpace X]
    (a : ℝ → X) (ha : Isometry a) (s : ℝ) : Isometry (fun t : ℝ => a (s-t)) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [ha.dist_eq,Real.dist_eq,Real.dist_eq]
  have he : s-u-(s-v) = -(u-v) := by ring
  rw [he,abs_neg]

/-- A literal whole unit-speed hyperbolic line joining the two actual points,
with exact original distance as its positive parameter interval. -/
lemma exists_oriented_isometric_line (p q : ℍ) (hpq : p ≠ q) :
    ∃ a : ℝ → ℍ, Isometry a ∧ a 0=p ∧ a (dist p q)=q := by
  obtain ⟨b,hb,⟨s,hs⟩,⟨t,ht⟩,_⟩ := kleinSegment_isometric_line p q
  have hd : dist p q=|s-t| := by rw [←hs,←ht,hb.dist_eq,Real.dist_eq]
  have hst : s ≠ t := by intro h; exact hpq (hs.symm.trans (h ▸ ht))
  rcases hst.lt_or_gt with h | h
  · refine ⟨fun u => b (s+u),isometry_translate_parameter b hb s,by simpa using hs,?_⟩
    rw [hd,abs_of_neg (sub_neg.mpr h)]
    convert ht using 2
    ring
  · refine ⟨fun u => b (s-u),isometry_reverse_parameter b hb s,by simpa using hs,?_⟩
    rw [hd,abs_of_pos (sub_pos.mpr h)]
    convert ht using 2
    ring

/-- A genuine frontier-to-frontier geodesic subsegment of a short actual
segment between disjoint closed sets, with the original distance bound. -/
lemma closed_pair_short_frontier_segment (C D : Set ℍ)
    (hC : IsClosed C) (hD : IsClosed D) (hCD : Disjoint C D)
    (p q : ℍ) (hp : p∈C) (hq : q∈D) (B : ℝ) (hpq : dist p q<B) :
    ∃ a : ℝ → ℍ, ∃ ℓ : ℝ, 0<ℓ ∧ ℓ<B ∧ Isometry a ∧
      a 0∈frontier C ∧ a ℓ∈frontier D ∧
      ∀ t∈Ioo 0 ℓ,a t∉C∪D := by
  have hne : p≠q := by intro h; exact Set.disjoint_left.mp hCD hp (h ▸ hq)
  obtain ⟨a,ha,h0,hend⟩ := exists_oriented_isometric_line p q hne
  obtain ⟨s,t,hs,hst,ht,hCs,hDt,havoid,hbound⟩ :=
    ExteriorArc.closed_pair_exterior_subsegment C D hC hD hCD a ha.continuous
      (dist p q) dist_nonneg (by simpa only [h0] using hp) (by simpa only [hend] using hq)
  refine ⟨fun u => a (s+u),t-s,sub_pos.mpr hst,hbound.trans_lt hpq,
    isometry_translate_parameter a ha s,by simpa using hCs,?_,?_⟩
  · convert hDt using 2
    ring
  · intro u hu
    exact havoid (s+u) ⟨by linarith [hu.1],by linarith [hu.2]⟩

end WP.V5.Stage1.FirstExteriorArc
