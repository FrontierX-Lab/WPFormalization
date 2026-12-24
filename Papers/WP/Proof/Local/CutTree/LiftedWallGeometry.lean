import Papers.WP.Proof.Local.CutTree.DualGraph
import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.NativeCover
import Papers.WP.Proof.Local.ClusterHulls.LineFamilies

/-! The genuinely distinct lifted complete walls of the original finite
simple cut form a locally finite disjoint family in the native plane. -/

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped UpperHalfPlane
namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

theorem axis_parameter_period_reduction (P t : ℝ) (hP : 0 < P) :
    ∃ (r : ℝ) (n : ℤ), r ∈ Ico 0 P ∧ t = r + n * P := by
  let n := ⌊t / P⌋
  let r := t - n * P
  have hlo := (le_div_iff₀ hP).mp (Int.floor_le (t / P))
  have hhi := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (t / P))
  change t < ((n : ℝ) + 1) * P at hhi
  refine ⟨r,n,⟨sub_nonneg.mpr hlo,?_⟩,(sub_add_cancel _ _).symm⟩
  change t - n * P < P
  linarith only [hhi]

private theorem axis_powers_shift (a : PSLAxis Gamma) (n : ℤ) (t : ℝ) :
    (a.deck ^ n : Deck Gamma) • a.axis t = a.axis (t + n * a.period) := by
  have general (g : Deck Gamma) (p : ℝ) (h : ∀ s, g • a.axis s = a.axis (s + p))
      (k : ℕ) : ∀ s : ℝ, (g ^ k : Deck Gamma) • a.axis s = a.axis (s + k * p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro s
      rw [pow_succ', mul_smul, ih, h, Nat.cast_succ]
      congr 1
      ring
  cases n with
  | ofNat k => simpa using general a.deck a.period a.translates k t
  | negSucc k =>
    have hi (s : ℝ) : (a.deck⁻¹ : Deck Gamma) • a.axis s =
        a.axis (s + -a.period) := by
      apply (isometry_smul ℍ (a.deck : PSL2)).injective
      change (a.deck : PSL2) • ((a.deck : PSL2)⁻¹ • a.axis s) =
        (a.deck : PSL2) • a.axis (s - a.period)
      rw [smul_inv_smul]
      rw [a.translates, sub_add_cancel]
    rw [zpow_negSucc,←inv_pow]
    simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_mul, mul_neg] using
      general a.deck⁻¹ (-a.period) hi (k+1) t

/-- Period powers preserve the whole genuine axis and reduce each point
on a true lifted wall to its one-period representative. -/
theorem lift_point_primitive_period (a : PSLAxis Gamma) (g : Deck Gamma) {x : ℍ}
    (hx : x ∈ (fun z : ℍ => (g : PSL2) • z) '' range a.axis) :
    ∃ (d : Deck Gamma) (r : ℝ), r ∈ Ico 0 a.period ∧
      (fun z : ℍ => (d : PSL2) • z) '' range a.axis =
        (fun z : ℍ => (g : PSL2) • z) '' range a.axis ∧
      (d : PSL2) • a.axis r = x := by
  obtain ⟨_,⟨t,rfl⟩,rfl⟩ := hx
  obtain ⟨r,n,hr,ht⟩ := axis_parameter_period_reduction a.period t a.period_pos
  let d := g * a.deck ^ n
  have hMove (s : ℝ) : (d : PSL2) • a.axis s = (g : PSL2) • a.axis (s + n * a.period) := by
    change d • a.axis s = g • a.axis (s + n * a.period)
    rw [show d = g * a.deck ^ n from rfl,mul_smul,axis_powers_shift Gamma a n s]
  refine ⟨d,r,hr,?_,by rw [hMove,←ht]⟩
  rw [← Set.range_comp, ← Set.range_comp]
  apply Subset.antisymm
  · rintro _ ⟨s,rfl⟩
    exact ⟨s + n * a.period,(hMove s).symm⟩
  · rintro _ ⟨s,rfl⟩
    refine ⟨s - n * a.period,?_⟩
    change (d : PSL2) • a.axis (s-n*a.period) = (g : PSL2) • a.axis s
    rw [hMove,sub_add_cancel]

theorem native_lifted_wall_isLine (L : LiftedWall Gamma cut) :
    WP.V5.Local.ClusterHulls.IsLine L.val := by
  obtain ⟨i,g,hL⟩ := L.property
  rw [hL, ← Set.range_comp]
  exact ⟨_, (isometry_smul ℍ (g : PSL2)).comp (cut i).isometry, rfl⟩

theorem native_lifted_wall_closed (L : LiftedWall Gamma cut) : IsClosed L.val := by
  obtain ⟨a,ha,hL⟩ := native_lifted_wall_isLine Gamma cut L
  rw [← hL]
  exact ha.isClosedEmbedding.isClosed_range

theorem native_lifted_walls_finite_meeting_compact (K : Set ℍ) (hK : IsCompact K) :
    {L : LiftedWall Gamma cut | (L.val ∩ K).Nonempty}.Finite := by
  let periodSegment (i : Fin m) : Set ℍ := (cut i).axis '' Icc 0 (cut i).period
  let T (i : Fin m) : Set (Deck Gamma) :=
    {g | ((fun z : ℍ => g • z) '' periodSegment i ∩ K).Nonempty}
  have hT (i : Fin m) : (T i).Finite :=
    finite_disjoint_inter_image (isCompact_Icc.image (cut i).isometry.continuous) hK
  let Lmap (i : Fin m) (g : Deck Gamma) : LiftedWall Gamma cut :=
    ⟨(fun z : ℍ => (g : PSL2) • z) '' range (cut i).axis,i,g,rfl⟩
  have hf : (⋃ i, Lmap i '' T i).Finite := by
    simpa only [Set.biUnion_univ] using
      ((Set.finite_univ : (univ : Set (Fin m)).Finite).biUnion
        (fun i _ => (hT i).image (Lmap i)))
  apply hf.subset
  intro L hMeet
  obtain ⟨i,g,hL⟩ := L.property
  obtain ⟨x,hx,hKx⟩ := hMeet
  rw [hL] at hx
  obtain ⟨d,r,hr,hEq,hdr⟩ := lift_point_primitive_period Gamma (cut i) g hx
  have hd : d ∈ T i := ⟨x,⟨_,⟨r,⟨hr.1,hr.2.le⟩,rfl⟩,hdr⟩,hKx⟩
  exact mem_iUnion.mpr ⟨i,d,hd,Subtype.ext (hEq.trans hL.symm)⟩

theorem native_lifted_walls_locallyFinite :
    LocallyFinite (fun L : LiftedWall Gamma cut => L.val) := by
  intro x
  refine ⟨ball x 1,ball_mem_nhds _ zero_lt_one,?_⟩
  apply (native_lifted_walls_finite_meeting_compact Gamma cut
    (closedBall x 1) (isCompact_closedBall _ _)).subset
  rintro L ⟨p,hpL,hpB⟩
  exact ⟨p,hpL,mem_closedBall.mpr (mem_ball.mp hpB).le⟩

theorem native_lifted_walls_disjoint (hs : IsSimpleCut Gamma cut) :
    Pairwise fun a b : LiftedWall Gamma cut => Disjoint a.val b.val := by
  intro L M hne
  apply Set.disjoint_left.mpr
  intro x hxL hxM
  obtain ⟨i,g,hL⟩ := L.property
  obtain ⟨j,h,hM⟩ := M.property
  rw [hL] at hxL
  rw [hM] at hxM
  by_cases hij : i = j
  · subst j
    obtain ⟨d,r,hr,heL,hx⟩ := lift_point_primitive_period Gamma (cut i) g hxL
    obtain ⟨e,s,hs',heM,hy⟩ := lift_point_primitive_period Gamma (cut i) h hxM
    have hproj : projection Gamma ((cut i).axis r) = projection Gamma ((cut i).axis s) := by
      calc
        _ = projection Gamma x := (projection_smul Gamma d _).symm.trans
          (congrArg (projection Gamma) hx)
        _ = _ := (congrArg (projection Gamma) hy).symm.trans (projection_smul Gamma e _)
    have hrs := hs.1 i hr hs' hproj
    subst s
    let := WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree
      Gamma.val.group Gamma.property.2
    have hde : d = e := IsCancelSMul.right_cancel _ _ ((cut i).axis r) (hx.trans hy.symm)
    subst e
    exact hne (Subtype.ext (hL.trans (heL.symm.trans (heM.trans hM.symm))))
  · obtain ⟨z,hz,hzx⟩ := hxL
    obtain ⟨w,hw,hwx⟩ := hxM
    apply Set.disjoint_left.mp (hs.2 i j hij)
    · exact ⟨z,hz,(projection_smul Gamma g z).symm.trans (congrArg (projection Gamma) hzx)⟩
    · exact ⟨w,hw,(projection_smul Gamma h w).symm.trans (congrArg (projection Gamma) hwx)⟩

end WP.V5.Local.CutTree
