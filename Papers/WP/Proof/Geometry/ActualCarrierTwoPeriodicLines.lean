import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.OrbitMonodromy
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

/-! The original period on a genuine lifted axis belongs to the based
carrier. Two different axes yield noncyclic monodromy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CyclicFaces

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.Periods
open Axial.AxisClassification Axial.PrimitiveRoots Axial.Uniqueness

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π" => OrbitSurface.projection Γ

/-- Joining a point of an actual translated line in the upstairs carrier
places the exact period of that line in the actual based subgroup. -/
theorem periodic_line_period_mem_subregionDeckGroup
    (U : Set (OrbitSurface Γ)) (z : ℍ) (hz : π z ∈ U)
    (g : Γ) (a : ℝ → ℍ) (ha : Continuous a) (L t : ℝ)
    (hPeriod : ∀ r, g • a r = a (r + L)) (hTrace : π '' range a ⊆ U)
    (hJoin : JoinedIn (π ⁻¹' U) z (a t)) : g ∈ subregionDeckGroup Γ U z hz := by
  let V := π ⁻¹' U
  let e : Path (a t) (g • a t) :=
    ⟨⟨fun q => a (t + L*q.val),ha.comp (continuous_const.add
      (continuous_const.mul continuous_subtype_val))⟩,by simp,by simp [hPeriod]⟩
  have hE : JoinedIn V (a t) (g • a t) := ⟨e,fun q =>
    hTrace ⟨e q,⟨t+L*q.val,rfl⟩,rfl⟩⟩
  have hMap : (fun w : ℍ => g • w) '' V ⊆ V := by
    rintro _ ⟨w,hw,rfl⟩
    change π (g • w) ∈ U
    rwa [OrbitSurface.projection_smul]
  have hBack : JoinedIn V (g • a t) (g • z) := (hJoin.symm.map
    (isometry_smul ℍ (g : SL(2, ℝ))).continuous.continuousOn).mono hMap
  exact (mem_subregionDeckGroup_iff_joinedIn Γ U z hz g).mpr (hJoin.trans (hE.trans hBack))

omit [DiscreteTopology ↥Γ] in
private theorem same_axis_of_commuting_periods (g h : Γ) (a b : ℝ → ℍ)
    (ha : Isometry a) (hb : Isometry b) (L M : ℝ) (hL : 0 < L) (hM : 0 < M)
    (hg : ∀ t, (g : SL(2, ℝ)) • a t = a (t + L))
    (hh : ∀ t, (h : SL(2, ℝ)) • b t = b (t + M)) (hc : Commute h g) : range a = range b := by
  obtain ⟨r,hr⟩ := exists_shift_of_commute Γ g h a ha L hL hg hc
  have hrne : r ≠ 0 := by
    intro he
    have hf : h • a 0 = a 0 := by
      change (h : SL(2, ℝ)) • a 0 = a 0
      simpa only [he,add_zero] using hr 0
    have hOne := IsCancelSMul.eq_one_of_smul hf
    have hFix : b 0 = b M := by
      have hw := hh 0
      rw [hOne,Subgroup.coe_one,one_smul,zero_add] at hw
      exact hw
    exact hM.ne (hb.injective hFix)
  have hHyper := hyperbolic_of_positive_axis h b hb M hM hh
  have hbAxis := range_axis_eq h hHyper b hb M hM hh
  rcases lt_or_gt_of_ne hrne with hn | hp
  · let a' := fun t : ℝ => a (-t)
    have ha' : Isometry a' := by
      intro s t
      rw [show a' s = a (-s) from rfl,show a' t = a (-t) from rfl,ha.edist_eq]
      exact (Isometry.of_dist_eq (f := fun x : ℝ => -x) (fun _ _ => dist_neg_neg _ _)).edist_eq _ _
    have hShift (t : ℝ) : (h : SL(2, ℝ)) • a' t = a' (t + -r) := by
      dsimp only [a']
      rw [hr]
      congr 1
      ring
    have hRange : range a' = range a := by
      ext z
      constructor
      · rintro ⟨s,rfl⟩
        exact mem_range_self (-s)
      · rintro ⟨s,rfl⟩
        exact ⟨-s,by simp [a']⟩
    exact hRange.symm.trans ((range_axis_eq h hHyper a' ha' (-r) (neg_pos.mpr hn) hShift).trans
      hbAxis.symm)
  · exact (range_axis_eq h hHyper a ha r hp hr).trans hbAxis.symm

/-- Periods of two distinct original lines in one based carrier force
noncyclic monodromy, whether or not the projected boundary labels agree. -/
theorem subregionDeckGroup_not_isCyclic_of_two_periodic_lines
    (U : Set (OrbitSurface Γ)) (z : ℍ) (hz : π z ∈ U)
    (g h : Γ) (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b)
    (L M t u : ℝ) (hL : 0 < L) (hM : 0 < M)
    (hg : ∀ s, g • a s = a (s + L)) (hh : ∀ s, h • b s = b (s + M))
    (hTraceA : π '' range a ⊆ U) (hTraceB : π '' range b ⊆ U)
    (hJoinA : JoinedIn (π ⁻¹' U) z (a t)) (hJoinB : JoinedIn (π ⁻¹' U) z (b u))
    (hne : range a ≠ range b) : ¬ IsCyclic (subregionDeckGroup Γ U z hz) := by
  have hgin := periodic_line_period_mem_subregionDeckGroup Γ U z hz g a ha.continuous L t
    hg hTraceA hJoinA
  have hhin := periodic_line_period_mem_subregionDeckGroup Γ U z hz h b hb.continuous M u
    hh hTraceB hJoinB
  intro hC
  let S := subregionDeckGroup Γ U z hz
  let : IsCyclic S := hC
  let : CommGroup S := IsCyclic.commGroup
  have hc : Commute h g := congrArg Subtype.val (Commute.all (⟨h,hhin⟩ : S) ⟨g,hgin⟩).eq
  exact hne (same_axis_of_commuting_periods Γ g h a b ha hb L M hL hM hg hh hc)

end WP.V5.Stage1.CyclicFaces
