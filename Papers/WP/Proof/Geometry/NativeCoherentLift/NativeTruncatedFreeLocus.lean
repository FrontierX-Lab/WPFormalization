import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeTruncatedDirichlet
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletSideContacts

/-! The original noncompact radius cell meets the radius sphere away from
all identifications. The same strict region is open in the original plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet

/-- Genuine strict comparisons for the original deck, omitting the identity. -/
def nativeDirichletFreeLocus (Γ : Subgroup PSL2) : Set ℍ :=
  {x | ∀ a : Γ, a ≠ 1 → dist x UpperHalfPlane.I < dist x (a • UpperHalfPlane.I)}

theorem nativeDirichletFreeLocus_subset (Γ : Subgroup PSL2) :
    nativeDirichletFreeLocus Γ ⊆ nativeClosedDirichlet Γ := by
  intro x hx a
  by_cases h : a = 1
  · simp [h]
  · exact (hx a h).le

variable (Γ : Subgroup PSL2) [hDisc : DiscreteTopology Γ] (hTF : TorsionFree Γ)

include hDisc hTF in
theorem isOpen_nativeDirichletFreeLocus : IsOpen (nativeDirichletFreeLocus Γ) := by
  classical
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  let z := UpperHalfPlane.I
  let r := dist x z + 1
  obtain ⟨F, _, hF⟩ := exists_nativeTruncatedDirichlet_comparisons Γ hTF r
  let A : Set ℍ := ⋂ a : {a : F // a.val ≠ 1}, {y : ℍ | dist y z < dist y (a.val.val • z)}
  have hOpen : IsOpen A := isOpen_iInter_of_finite fun a => isOpen_lt
      (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  refine ⟨ball z r ∩ A, ?_, isOpen_ball.inter hOpen, ?_⟩
  · intro y hy a ha
    by_cases h : a ∈ F
    · exact mem_iInter.mp hy.2 ⟨⟨a, h⟩, ha⟩
    · exact hF y (ball_subset_closedBall hy.1) a h
  · exact ⟨(lt_add_one (dist x z)), mem_iInter.mpr fun a => hx a.val.val a.property⟩

private theorem strict_comparison_to_klein (z w x : ℍ) :
    dist x z < dist x w ↔ kleinDistanceForm z w (klein x) < 0 := by
  constructor
  · intro h
    apply lt_of_le_of_ne ((dist_le_iff_klein_halfplane z w x).mp h.le)
    exact fun he => h.ne ((dist_eq_iff_kleinDistanceForm_zero z w x).mpr he)
  · intro h
    apply lt_of_le_of_ne ((dist_le_iff_klein_halfplane z w x).mpr h.le)
    exact fun he => h.ne ((dist_eq_iff_kleinDistanceForm_zero z w x).mp he)

include hDisc hTF in
theorem exists_nativeDirichletFreeLocus_radius_contact {r : ℝ} (hr : 0 < r)
    (hP : nativeRadiusPatch Γ hTF r ≠ univ) :
    (sphere UpperHalfPlane.I r ∩ nativeDirichletFreeLocus Γ).Nonempty := by
  let S := nativeSurfaceGroup Γ hTF
  let z := UpperHalfPlane.I
  have hex : ∃ q : OrbitSurface S, q ∉ nativeRadiusPatch Γ hTF r := by
    by_contra! he
    exact hP (eq_univ_of_forall he)
  obtain ⟨q, hq⟩ := hex
  obtain ⟨x, hx⟩ := native_closed_dirichlet_projection_surjective Γ hTF q
  have hxFar : r < dist x.val z := lt_of_not_ge fun h => hq ⟨x.val, h, hx⟩
  let f (t : Icc (0 : ℝ) 1) := dist (kleinSegment z x.val t) z
  have hCont : Continuous f :=
    ((continuous_kleinSegment z).comp (continuous_const.prodMk continuous_id)).dist continuous_const
  have h0 : (0 : ℝ) ∈ range f := ⟨⟨0, by norm_num⟩, by simp only [f, kleinSegment_zero, dist_self]⟩
  have h1 : dist x.val z ∈ range f := ⟨⟨1, by norm_num⟩, by simp only [f, kleinSegment_one]⟩
  obtain ⟨t, ht⟩ := (isPreconnected_range hCont).ordConnected.out h0 h1 ⟨hr.le, hxFar.le⟩
  have ht' : (t : ℝ) < 1 := by
    apply lt_of_le_of_ne t.property.2
    intro he
    have ht'' : t = ⟨1, by norm_num⟩ := Subtype.ext he
    rw [ht''] at ht
    have he' : dist x.val z = r := by simpa only [f, kleinSegment_one] using ht
    exact hxFar.ne he'.symm
  refine ⟨kleinSegment z x.val t, ht, ?_⟩
  intro a ha
  have hzA : a • z ≠ z := by
    intro he
    apply ha (WP.V5.RootedHolonomy.eq_one_of_fixed_of_discrete_no_finite_order Γ ?_ a z he)
    intro b hb
    obtain ⟨n, hn, hn'⟩ := hb.exists_pow_eq_one
    exact hTF b n hn hn'
  have hzlt : dist z z < dist z (a • z) := by
    rw [dist_self]
    exact dist_pos.mpr hzA.symm
  apply (strict_comparison_to_klein _ _ _).mpr
  rw [klein_kleinSegment, kleinDistanceForm_combo _ _ _ _ _ _ (by ring)]
  exact add_neg_of_neg_of_nonpos
    (mul_neg_of_pos_of_neg (sub_pos.mpr ht') ((strict_comparison_to_klein _ _ _).mp hzlt))
    (mul_nonpos_of_nonneg_of_nonpos t.property.1 ((dist_le_iff_klein_halfplane _ _ _).mp (x.property a)))

/-- A true free-locus point has singleton fiber among points in the same
closed cell, in particular among points of the truncated original cell. -/
theorem nativeDirichletFreeLocus_singleton_fiber (x y : nativeClosedDirichlet Γ)
    (hx : x.val ∈ nativeDirichletFreeLocus Γ)
    (he : projection (nativeSurfaceGroup Γ hTF) x.val = projection (nativeSurfaceGroup Γ hTF) y.val) : x = y := by
  obtain ⟨a, ha, hY⟩ := (native_closed_dirichlet_fibre_contact Γ hTF x y).mp he
  have ha' : a = 1 := by
    by_contra hn
    exact (hx a hn).ne ha
  apply Subtype.ext
  simpa only [ha', inv_one, one_smul] using hY.symm

#print axioms isOpen_nativeDirichletFreeLocus
#print axioms exists_nativeDirichletFreeLocus_radius_contact
#print axioms nativeDirichletFreeLocus_singleton_fiber

end WP.V5.Stage1.CoherentLift
