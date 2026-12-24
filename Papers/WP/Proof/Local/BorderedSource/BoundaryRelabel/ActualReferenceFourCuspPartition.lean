import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ReferenceCircleContractions
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FilledCuspDeckTransport
import Papers.WP.Proof.Local.BorderedSource.ReferenceNonperipheralAxes
import Papers.WP.Proof.Local.BorderedSource.ReferenceJordanChart

/-! Every simple physical waist of the complete four-ended reference
has exactly two finite marked centers on its bounded Jordan shore. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Metric Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.BorderedSource

open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicCusps
open WP.Topology.PlanarJordanBridge
open WP.V5.Local.CuspLabels (axis_isAxial parabolic_not_axial)
open WP.V5.Spectral.MixedPeripheralProof (parabolic_conjugate)
open WP.V5.Stage1.NativePantsCatalogue (primitive_parabolic_zpow)

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val (n+1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
local notation "Q" => FilledPoint l.group
local notation "e" => peripheralCuspClassEquiv R.val l P
local notation "root" => newPoint l.group (e (Fin.last n))
local notation "T" => {p : Q // p ≠ root}
local notation "mark[" D ";" i "]" => D (labelInPlane P l i)

/-- An axial word cannot be represented by any loop in an original
filled cusp disk. The same coherent lift is used to read its period. -/
theorem axial_loop_not_in_original_cusp_disk
    (g : ClosedLoop Old) (G : C(unitInterval,ℍ)) (hG : π ∘ G = g.map)
    (γ : l.group) (hEnd : G 1 = (γ : SL(2,ℝ)) • G 0)
    (hAx : IsAxial (l.equivalence γ : PSL2)) (j : Fin (n+1)) :
    ¬ (∀ t, oldPoint l.group (g.map t) ∈ range (centerChart l.group (e j))) := by
  intro hInside
  let a := peripheralPrimitive R.val l P j
  obtain ⟨d,m,hm⟩ := deck_conjugate_power_in_center_chart l.group a g G hG γ hEnd hInside
  by_cases hm0 : m = 0
  · have hγ : γ = 1 := by simpa only [hm0,zpow_zero,mul_one,mul_inv_cancel] using hm
    exact axial_ne_one hAx (by simp only [hγ,map_one,OneMemClass.coe_one])
  · have hPar := primitive_parabolic_zpow R.val l a m hm0
    have hEq : (l.equivalence γ : PSL2) =
        (l.equivalence d : PSL2) * (l.equivalence (a.val ^ m) : PSL2) * (l.equivalence d : PSL2)⁻¹ := by
      rw [hm,map_mul,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv]
    rw [hEq] at hAx
    exact parabolic_not_axial (parabolic_conjugate _ _ hPar) hAx

private theorem axial_loop_not_freely_constant
    (f g : ClosedLoop Old) (hfg : f.FreelyHomotopic g)
    (F : C(unitInterval,ℍ)) (hF : π ∘ F = f.map)
    (γ : l.group) (hEnd : F 1 = (γ : SL(2,ℝ)) • F 0)
    (hAx : IsAxial (l.equivalence γ : PSL2))
    (hConst : ∀ t, g.map t = g.map 0) : False := by
  obtain ⟨G,hG,hGEnd⟩ := exists_lift_of_freelyHomotopic l.group f g hfg F hF γ hEnd
  let K : C(unitInterval,ℍ) := ⟨fun _ => G 0,continuous_const⟩
  have hComp : π ∘ G = π ∘ K := by
    funext t
    exact (congrFun hG t).trans ((hConst t).trans (congrFun hG 0).symm)
  have hEq := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_isCoveringMap l.group).eq_of_comp_eq
    G.continuous K.continuous hComp (0 : unitInterval) rfl
  have hFix : γ • G 0 = G 0 := hGEnd.symm.trans (congrFun hEq 1)
  have hγ : γ = 1 := IsCancelSMul.eq_one_of_smul hFix
  exact axial_ne_one hAx (by simp only [hγ,map_one,OneMemClass.coe_one])

private theorem axial_loop_not_shrink_to_finite_cusp
    (D : T ≃ₜ ℂ) (f : ClosedLoop Old)
    (hCircle : ∀ t : unitInterval, D (oldInPlane P l (f.map t)) = (circleParam (t:ℝ)).val)
    (F : C(unitInterval,ℍ)) (hF : π ∘ F = f.map)
    (γ : l.group) (hEnd : F 1 = (γ : SL(2,ℝ)) • F 0)
    (hAx : IsAxial (l.equivalence γ : PSL2))
    (i : Fin n) (hi : ‖mark[D;i]‖ < 1)
    (hOutside : ∀ j : Fin n, j ≠ i → 1 < ‖mark[D;j]‖) : False := by
  let U := range (centerChart l.group (e i.castSucc))
  let c := mark[D;i]
  let H : ℂ → Q := Subtype.val ∘ D.symm
  have hH : Continuous H := continuous_subtype_val.comp D.symm.continuous
  have hc : H c ∈ U := by
    change (D.symm (D (labelInPlane P l i))).val ∈ U
    rw [D.symm_apply_apply]
    exact (newPoint_mem_center_range l.group _ _).mpr rfl
  have hU : IsOpen (H ⁻¹' U) :=
    (centerChart_isOpenEmbedding l.group (e i.castSucc)).isOpen_range.preimage hH
  obtain ⟨η,hη,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hc)
  let ε := min (1/2 : ℝ) (η/3)
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hη (by norm_num))
  have hε₁ : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεη : ε ≤ η/3 := min_le_right _ _
  obtain ⟨g,hg,hShrink⟩ := reference_shrink_circle P l D f hCircle c hi ε hε.le hε₁ (fun j => by
    by_cases hj : j = i
    · subst j
      exact Or.inr ⟨rfl,hε⟩
    · exact Or.inl (hOutside j hj))
  obtain ⟨G,hG,hGEnd⟩ := exists_lift_of_freelyHomotopic l.group f g hg F hF γ hEnd
  apply axial_loop_not_in_original_cusp_disk P l g G hG γ hGEnd hAx i.castSucc
  intro t
  have hSmall : D (oldInPlane P l (g.map t)) ∈ ball c η := by
    rw [mem_ball,dist_eq_norm,hShrink,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hε.le]
    have hTri := norm_sub_le (circleParam (t:ℝ)).val c
    rw [norm_reference_circle t] at hTri
    have hLess : ε * ‖(circleParam (t:ℝ)).val - c‖ ≤ ε * 2 :=
      mul_le_mul_of_nonneg_left (hTri.trans (by linarith only [hi])) hε.le
    linarith only [hLess,hεη,hη]
  have hMem := hBall hSmall
  change (D.symm (D (oldInPlane P l (g.map t)))).val ∈ U at hMem
  rwa [D.symm_apply_apply] at hMem

private theorem axial_loop_not_expand_to_root_cusp [CompactSpace Q]
    (D : T ≃ₜ ℂ) (f : ClosedLoop Old)
    (hCircle : ∀ t : unitInterval, D (oldInPlane P l (f.map t)) = (circleParam (t:ℝ)).val)
    (F : C(unitInterval,ℍ)) (hF : π ∘ F = f.map)
    (γ : l.group) (hEnd : F 1 = (γ : SL(2,ℝ)) • F 0)
    (hAx : IsAxial (l.equivalence γ : PSL2))
    (hInside : ∀ j : Fin n, ‖mark[D;j]‖ < 1) : False := by
  let U := range (centerChart l.group (e (Fin.last n)))
  have hRoot : root ∈ U := (newPoint_mem_center_range l.group _ _).mpr rfl
  have hK : IsCompact (Uᶜ : Set Q) :=
    (centerChart_isOpenEmbedding l.group (e (Fin.last n))).isOpen_range.isClosed_compl.isCompact
  let _ : CompactSpace (Uᶜ : Set Q) := isCompact_iff_compactSpace.mp hK
  let H (p : (Uᶜ : Set Q)) : T := ⟨p.val,fun h => p.property (h.symm ▸ hRoot)⟩
  have hB : IsCompact (range (D ∘ H)) := isCompact_range
    (D.continuous.comp (continuous_subtype_val.subtype_mk _))
  obtain ⟨b,hb⟩ := hB.isBounded.subset_closedBall (0 : ℂ)
  let r := max 1 (b+1)
  have hr : 1 ≤ r := le_max_left _ _
  have hbr : b < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨g,hg,hExpand⟩ := reference_expand_circle P l D f hCircle r hr hInside
  obtain ⟨G,hG,hGEnd⟩ := exists_lift_of_freelyHomotopic l.group f g hg F hF γ hEnd
  apply axial_loop_not_in_original_cusp_disk P l g G hG γ hGEnd hAx (Fin.last n)
  intro t
  by_contra ht
  let p : (Uᶜ : Set Q) := ⟨oldPoint l.group (g.map t),ht⟩
  have hMem := hb (mem_range_self p)
  change D (oldInPlane P l (g.map t)) ∈ closedBall (0:ℂ) b at hMem
  rw [mem_closedBall,dist_zero_right,hExpand] at hMem
  exact (not_le_of_gt hbr) hMem

/-- On the genuine four-cusped reference an axial circle in a normalized
filled Jordan chart encloses exactly two of the three finite labels. -/
theorem original_four_cusp_axis_normalized_partition
    (P₀ : PeripheralSystem R.val (3+1))
    (D : {p : Q // p ≠ newPoint l.group (peripheralCuspClassEquiv R.val l P₀ (Fin.last 3))} ≃ₜ ℂ)
    [CompactSpace Q]
    (f : ClosedLoop Old)
    (hCircle : ∀ t : unitInterval, D (oldInPlane P₀ l (f.map t)) = (circleParam (t:ℝ)).val)
    (F : C(unitInterval,ℍ)) (hF : π ∘ F = f.map)
    (γ : l.group) (hEnd : F 1 = (γ : SL(2,ℝ)) • F 0)
    (hAx : IsAxial (l.equivalence γ : PSL2)) :
    Nat.card {i : Fin 3 // ‖D (labelInPlane P₀ l i)‖ < 1} = 2 := by
  classical
  let mark (i : Fin 3) := D (labelInPlane P₀ l i)
  have hBoundary (j : Fin 3) : ‖mark j‖ ≠ 1 := by
    intro he
    let z : sphere (0:ℂ) 1 := ⟨mark j,by simpa only [mem_sphere,dist_zero_right] using he⟩
    obtain ⟨t,ht,he'⟩ := circleParam_surjOn (mem_univ z)
    let s : unitInterval := ⟨t,ht⟩
    have hMark : mark j ∈ range (fun x : Old => D (oldInPlane P₀ l x)) :=
      ⟨f.map s,(hCircle s).trans (congrArg Subtype.val he')⟩
    rw [reference_old_plane_range P₀ l D] at hMark
    exact hMark (mem_range_self j)
  let S := Finset.univ.filter (fun j : Fin 3 => ‖mark j‖ < 1)
  have hS (j : Fin 3) : j ∈ S ↔ ‖mark j‖ < 1 := by simp [S]
  have hOutside (j : Fin 3) (hj : j ∉ S) : 1 < ‖mark j‖ :=
    lt_of_le_of_ne (not_lt.mp (fun h => hj ((hS j).mpr h))) (hBoundary j).symm
  have hZero : S.card ≠ 0 := by
    intro h0
    have hEmpty := Finset.card_eq_zero.mp h0
    obtain ⟨g,hg,hShrink⟩ := reference_shrink_circle P₀ l D f hCircle 0
      (by simp) 0 le_rfl (by norm_num) (fun j => Or.inl (hOutside j (hEmpty ▸ Finset.notMem_empty j)))
    apply axial_loop_not_freely_constant l f g hg F hF γ hEnd hAx
    intro t
    apply (actual_reference_punctured_plane P₀ l D).injective
    apply Subtype.ext
    change D (oldInPlane P₀ l (g.map t)) = D (oldInPlane P₀ l (g.map 0))
    rw [hShrink t,hShrink 0,zero_smul,zero_smul]
  have hOne : S.card ≠ 1 := by
    intro h1
    obtain ⟨i,hI⟩ := Finset.card_eq_one.mp h1
    have hi := (hS i).mp (hI.symm ▸ Finset.mem_singleton_self i)
    apply axial_loop_not_shrink_to_finite_cusp P₀ l D f hCircle F hF γ hEnd hAx i hi
    intro j hj
    exact hOutside j (by simpa only [hI,Finset.mem_singleton] using hj)
  have hThree : S.card ≠ 3 := by
    intro h3
    have hAll : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h3)
    exact axial_loop_not_expand_to_root_cusp P₀ l D f hCircle F hF γ hEnd hAx
      (fun i => (hS i).mp (hAll.symm ▸ Finset.mem_univ i))
  have hLe : S.card ≤ 3 := S.card_le_univ.trans_eq (Fintype.card_fin 3)
  have hCard : S.card = 2 := by omega
  let E : {i : Fin 3 // ‖mark i‖ < 1} ≃ S :=
    Equiv.subtypeEquivRight hS |>.symm
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe,hCard]

/-- Normalize the genuine physical axis and read its two bounded
external labels on the same capped genus-zero reference sphere. -/
theorem original_four_cusp_axis_disk_end_count_of_compact_filling
    (P₀ : PeripheralSystem R.val (3+1))
    (D : {p : Q // p ≠ newPoint l.group (peripheralCuspClassEquiv R.val l P₀ (Fin.last 3))} ≃ₜ ℂ)
    [CompactSpace Q]
    (a : PSLAxis R.val) (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period)) :
    ∃ A : DiskBoundedBy (referenceAxisPlaneLoop P₀ l (liftHomeomorph R.val l) D a),
      Nat.card {i : Fin 3 // D (labelInPlane P₀ l i) ∈ interior (range A.map)} = 2 := by
  obtain ⟨A,J,hCircle,hRange,_⟩ := actual_reference_axis_jordan_disk P₀ l
    (liftHomeomorph R.val l) D a ha
  let F : C(unitInterval,ℍ) := ⟨fun t => a.axis (t.val*a.period),
    a.isometry.continuous.comp (continuous_subtype_val.mul continuous_const)⟩
  let γ := l.equivalence.symm a.deck
  have hAx : IsAxial (l.equivalence γ : PSL2) := by
    rw [l.equivalence.apply_symm_apply]
    exact axis_isAxial a
  have hEnd : F 1 = (γ : SL(2,ℝ)) • F 0 := by
    change a.axis (1*a.period) = (γ : SL(2,ℝ)) • a.axis (0*a.period)
    rw [one_mul,zero_mul,← lift_action R.val l γ,l.equivalence.apply_symm_apply,
      a.translates,zero_add]
  let f := SubgroupLoops.projectedLoop l.group F γ hEnd
  have hCircle' (t : unitInterval) :
      (D.trans J) (oldInPlane P₀ l (f.map t)) = (circleParam (t:ℝ)).val := by
    have proj (z : ℍ) : liftHomeomorph R.val l (π z) = projection R.val z := rfl
    have h := hCircle t
    rw [←proj,Homeomorph.symm_apply_apply] at h
    exact h
  have hCount := original_four_cusp_axis_normalized_partition l P₀ (D.trans J) f hCircle' F rfl γ hEnd hAx
  refine ⟨A,?_⟩
  let Eq : {i : Fin 3 // D (labelInPlane P₀ l i) ∈ interior (range A.map)} ≃
      {i : Fin 3 // ‖(D.trans J) (labelInPlane P₀ l i)‖ < 1} :=
    Equiv.subtypeEquivRight fun i => by
      rw [hRange]
      change J (D (labelInPlane P₀ l i)) ∈ ball (0:ℂ) 1 ↔ _
      rw [mem_ball,dist_zero_right]
      rfl
  exact (Nat.card_congr Eq).trans hCount

/-- Normalize the genuine physical axis and read its two bounded
external labels on the same capped genus-zero reference sphere. -/
theorem original_four_cusp_axis_disk_end_count
    (P₀ : PeripheralSystem R.val (3+1))
    (D : {p : Q // p ≠ newPoint l.group (peripheralCuspClassEquiv R.val l P₀ (Fin.last 3))} ≃ₜ ℂ)
    (hCap : ClosedPlanarBoundaryCapping) (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (hg : geometricGenus l.group hf = 0)
    (a : PSLAxis R.val) (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period)) :
    ∃ A : DiskBoundedBy (referenceAxisPlaneLoop P₀ l (liftHomeomorph R.val l) D a),
      Nat.card {i : Fin 3 // D (labelInPlane P₀ l i) ∈ interior (range A.map)} = 2 := by
  have hC := actual_filled_sphere_of_core_genus_zero l.group hCap hf hg
  obtain ⟨E⟩ := hC
  let _ : CompactSpace Q := (E.trans WP.Topology.StandardOrientable.sphereModelHomeomorph).symm.compactSpace
  exact original_four_cusp_axis_disk_end_count_of_compact_filling l P₀ D a ha

#print axioms axial_loop_not_in_original_cusp_disk
#print axioms original_four_cusp_axis_normalized_partition
#print axioms original_four_cusp_axis_disk_end_count_of_compact_filling
#print axioms original_four_cusp_axis_disk_end_count

end WP.V5.Local.BorderedSource
