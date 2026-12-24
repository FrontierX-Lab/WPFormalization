import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.GeneratingWindowInteriorWaist
import Papers.WP.Proof.Local.BallBorel.DisplacementRoots

/-! An axial line carried by a single actual waist frontier is a nonzero
power of that boundary class, with its original physical length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordGraphBorel WP.V5.Local.CutTree WP.V5.Local.BallBorel
open WP.Geometry.HyperbolicDirichlet WP.V5.Local.FullWordCut WP.V5.Local.ParabolicCut

/-- A connected actual geodesic in the lifts of a simple waist lies on one
lift. Its deck mover is a nonzero signed power of that waist on the same lift. -/
theorem axial_on_waist_lifts_is_boundary_power (Γ : SurfaceGroup)
    (a b : PSL2) (haΓ : a ∈ Γ.val.group) (ha : IsAxial a)
    (hb : IsPrimitiveIn Γ.val.group b) (hbAx : IsAxial b) (hB : hasSimpleWaistTrace Γ b)
    (hIn : axisSet a ⊆ translatedAxis Γ b) :
    ∃ (g : Deck Γ) (j : ℤ), j ≠ 0 ∧ a = (g : PSL2)*b^j*(g : PSL2)⁻¹ ∧
      axisSet a ⊆ (fun z : ℍ => (g : PSL2) • z) '' axisSet b := by
  obtain ⟨f,hf,P,hP,hF⟩ := hbAx
  let B : PSLAxis Γ := ⟨⟨b,hb.1⟩,f,hf,P,hP,hF,fun c m hm he =>
    hb.2.2 c.val c.property m hm (congrArg Subtype.val he)⟩
  let cut : Fin 1 → PSLAxis Γ := fun _ => B
  have hBLine : axisSet b = range f := axisSet_eq_range b f hf P hP hF
  have hCut : IsSimpleCut Γ cut :=
    ⟨fun _ => (hasSimpleWaistTrace_iff_proj_injective Γ b hb.1 f hf P hP hF).mp hB,
      fun i j h => (h (Subsingleton.elim i j)).elim⟩
  have hWalls : translatedAxis Γ b = ⋃ L : LiftedWall Γ cut, L.val := by
    ext z
    constructor
    · intro hz
      obtain ⟨g,w,hw,rfl⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨⟨(fun x : ℍ => (g : PSL2) • x) '' range f,0,g,rfl⟩,
        w,hBLine ▸ hw,rfl⟩
    · intro hz
      obtain ⟨L,hzL⟩ := mem_iUnion.mp hz
      obtain ⟨i,g,hL⟩ := L.property
      rw [hL] at hzL
      obtain ⟨w,hw,rfl⟩ := hzL
      exact mem_iUnion.mpr ⟨g,w,hBLine.symm ▸ hw,rfl⟩
  have ha_ne := axial_ne_one ha
  obtain ⟨f₁,hf₁,P₁,hP₁,hF₁⟩ := ha
  have hA : axisSet a = range f₁ := axisSet_eq_range a f₁ hf₁ P₁ hP₁ hF₁
  let y := f₁ 0
  have hY : y ∈ axisSet a := hA.symm ▸ mem_range_self 0
  have hY' : a • y ∈ axisSet a := by
    rw [hA]
    exact ⟨0+P₁,(hF₁ 0).symm⟩
  have hCover : axisSet a ⊆ ⋃ L : LiftedWall Γ cut, L.val := hWalls ▸ hIn
  obtain ⟨L,hyL⟩ := mem_iUnion.mp (hCover hY)
  let J := {M : LiftedWall Γ cut // M ≠ L}
  let U := ⋃ M : J, M.val.val
  have hU : IsClosed U := ((native_lifted_walls_locallyFinite Γ cut).comp_injective
    (Subtype.val_injective : Function.Injective (Subtype.val : J → LiftedWall Γ cut))).isClosed_iUnion
      (fun M => native_lifted_wall_closed Γ cut M.val)
  have hDis : Disjoint L.val U := by
    apply disjoint_left.mpr
    intro z hzL hzU
    obtain ⟨M,hzM⟩ := mem_iUnion.mp hzU
    exact disjoint_left.mp (native_lifted_walls_disjoint Γ cut hCut M.property.symm) hzL hzM
  have hInto : axisSet a ⊆ L.val ∪ U := by
    intro z hz
    obtain ⟨M,hzM⟩ := mem_iUnion.mp (hCover hz)
    by_cases he : M = L
    · exact Or.inl (he ▸ hzM)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨M,he⟩,hzM⟩)
  have hApre : IsPreconnected (axisSet a) := by rw [hA]; exact isPreconnected_range hf₁.continuous
  let A := ↥(axisSet a)
  let L₁ : Set A := Subtype.val ⁻¹' Uᶜ
  let L₂ : Set A := Subtype.val ⁻¹' L.valᶜ
  have hD₁₂ : Disjoint L₁ L₂ := by
    apply disjoint_left.mpr
    intro z hz₁ hz₂
    rcases hInto z.property with h | h
    · exact hz₂ h
    · exact hz₁ h
  have hCover' : (univ : Set A) ⊆ L₁ ∪ L₂ := by
    intro z _
    by_cases h : z.val ∈ U
    · exact Or.inr (fun h' => disjoint_left.mp hDis h' h)
    · exact Or.inl h
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hApre
  have hAll := isPreconnected_univ.subset_left_of_subset_union
    (hU.isOpen_compl.preimage continuous_subtype_val)
    ((native_lifted_wall_closed Γ cut L).isOpen_compl.preimage continuous_subtype_val)
    hD₁₂ hCover' ⟨⟨y,hY⟩,mem_univ _,fun h => disjoint_left.mp hDis hyL h⟩
  have hAL : axisSet a ⊆ L.val := by
    intro z hz
    have hNot : z ∉ U := hAll (mem_univ (⟨z,hz⟩ : A))
    exact (hInto hz).resolve_right hNot
  obtain ⟨i,g,hL⟩ := L.property
  have hL' : L.val = (fun z : ℍ => (g : PSL2) • z) '' axisSet b := by
    rw [hL,hBLine]
  rw [hL'] at hAL
  obtain ⟨u,hu,huY⟩ := hAL hY
  obtain ⟨v,hv,hvY⟩ := hAL hY'
  change (g : PSL2) • u = y at huY
  change (g : PSL2) • v = a • y at hvY
  let a' := (g : PSL2)⁻¹*a*(g : PSL2)
  have ha' : a' ∈ Γ.val.group :=
    Γ.val.group.mul_mem (Γ.val.group.mul_mem (Γ.val.group.inv_mem g.property) haΓ) g.property
  have he : a' • u = v := by
    dsimp only [a']
    rw [mul_smul,mul_smul,huY,← hvY,inv_smul_smul]
  have hHit : (axisSet b ∩ axisSet (a' * b * a'⁻¹)).Nonempty := by
    refine ⟨v,hv,?_⟩
    rw [axisSet_conjugate]
    exact ⟨u,hu,he⟩
  obtain ⟨j,hj⟩ := hB a' ha' hHit
  have hEq : a = (g : PSL2)*b^j*(g : PSL2)⁻¹ := by rw [← hj]; unfold a'; group
  exact ⟨g,j,fun h => ha_ne (by rw [hEq,h,zpow_zero,mul_one,mul_inv_cancel]),hEq,hAL⟩

/-- The true boundary-type alternative gives at least one period of the
original waist in physical length. -/
theorem axial_on_waist_lifts_length_ge (Γ : SurfaceGroup)
    (a b : PSL2) (haΓ : a ∈ Γ.val.group) (ha : IsAxial a)
    (hb : IsPrimitiveIn Γ.val.group b) (hbAx : IsAxial b) (hB : hasSimpleWaistTrace Γ b)
    (hIn : axisSet a ⊆ translatedAxis Γ b) :
    pslWaistLength b ≤ pslWaistLength a := by
  obtain ⟨g,j,hj,hEq,hAxis⟩ :=
    axial_on_waist_lifts_is_boundary_power Γ a b haΓ ha hb hbAx hB hIn
  obtain ⟨f,hf,P,hP,hF⟩ := hbAx
  obtain ⟨v,hv,Q,hQ,hV⟩ := ha
  have hA : v 0 ∈ axisSet a := by
    rw [axisSet_eq_range a v hv Q hQ hV]
    exact mem_range_self _
  rw [axisSet_eq_range b f hf P hP hF] at hAxis
  obtain ⟨w,⟨t,rfl⟩,hw⟩ := hAxis hA
  have hLen (y : ℍ) (hy : y = v 0) : dist y (a • y) = Q := by
    rw [hy,hV,hv.dist_eq,Real.dist_eq,zero_add,zero_sub,abs_neg,abs_of_nonneg hQ.le]
  have hCalc := hLen _ hw
  rw [hEq,mul_smul,mul_smul,inv_smul_smul,(isometry_smul ℍ (g : PSL2)).dist_eq,
    psl_zpow_smul_axis b f P hF,hf.dist_eq,Real.dist_eq,
    show t - (t+(j:ℝ)*P) = -(j:ℝ)*P by ring,
    neg_mul,abs_neg,abs_mul,abs_of_nonneg hP.le] at hCalc
  rw [pslWaistLength_eq_period a v hv Q hQ hV,pslWaistLength_eq_period b f hf P hP hF,← hCalc]
  have hj' : (1 : ℝ) ≤ |(j : ℝ)| := by
    rcases lt_or_gt_of_ne hj with h | h
    · rw [abs_of_neg (by exact_mod_cast h)]
      have hh : j ≤ -1 := by omega
      have hh' : (j : ℝ) ≤ -1 := by exact_mod_cast hh
      linarith
    · rw [abs_of_pos (by exact_mod_cast h)]
      exact_mod_cast (show 1 ≤ j by omega)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hj' hP.le

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
