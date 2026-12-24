import Papers.WP.Proof.Local.BorderedSource.MarkedPlaneLocalLoopHomotopy
import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkingPeripheralGerms
import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkedCurveWord
import Papers.WP.Proof.Local.WeilPetersson.MarkingQuotient
import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy

/-! A compactly supported physical plane gluing that fixes the actual
finite marks induces a positively marked automorphism. Fixed puncture
germs are only needed at infinity; the finite germs use actual local
free homotopies and the original peripheral lifts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open Set Metric Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicModel.SubgroupLoops (projectedLoop)
open WP.Topology.SimpleLoopPrimitive (mapLoop)
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge (circleParam)

variable {R : CofiniteSurfaceGroup} {k : ℕ} (P : PeripheralSystem R.val (k+1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
local notation "Q" => FilledPoint l.group
local notation "e" => peripheralCuspClassEquiv R.val l P
local notation "root" => newPoint l.group (e (Fin.last k))
local notation "T" => {p : Q // p ≠ root}
local notation "mark" => fun (D : T ≃ₜ ℂ) (j : Fin k) => D (labelInPlane P l j)
local notation "z" => fun (D : T ≃ₜ ℂ) (x : Old) => D (oldInPlane P l x)

private def recenterDisk (p : ℂ) (r : ℝ) (hr : r ≠ 0) : ℂ ≃ₜ ℂ where
  toFun w := r⁻¹ • (w-p)
  invFun v := r • v+p
  left_inv w := by
    change r • (r⁻¹ • (w-p)) + p = w
    rw [smul_inv_smul₀ hr,sub_add_cancel]
  right_inv v := by
    change r⁻¹ • (r • v + p - p) = v
    rw [add_sub_cancel_right,inv_smul_smul₀ hr]
  continuous_toFun := (continuous_const : Continuous (fun _ : ℂ => (r⁻¹:ℝ))).smul
    (continuous_id.sub continuous_const)
  continuous_invFun := ((continuous_const : Continuous (fun _ : ℂ => r)).smul continuous_id).add continuous_const

private theorem isolate_reference_mark_in_unit_disk (D : T ≃ₜ ℂ) (i : Fin k) :
    ∃ V : ℂ ≃ₜ ℂ, V (mark D i) = 0 ∧ ∀ j ≠ i, 1 < ‖V (mark D j)‖ := by
  let p := mark D i
  let Z : Set ℂ := (mark D) '' {j | j ≠ i}
  have hF : Z.Finite := (Set.toFinite {j : Fin k | j ≠ i}).image _
  have hp : p ∈ Zᶜ := by
    rintro ⟨j,hj,he⟩
    have hi := congrArg Subtype.val (D.injective he)
    change Sum.inr (e j.castSucc) = Sum.inr (e i.castSucc) at hi
    exact hj (Fin.castSucc_injective k ((peripheralCuspClassEquiv R.val l P).injective (Sum.inr.inj hi)))
  obtain ⟨ε,hε,hNeighborhood⟩ := Metric.mem_nhds_iff.mp (hF.isClosed.isOpen_compl.mem_nhds hp)
  let r := ε/2
  have hr : 0 < r := by dsimp [r]; positivity
  let V := recenterDisk p r hr.ne'
  refine ⟨V,?_,?_⟩
  · change r⁻¹ • (p-p) = 0
    rw [sub_self,smul_zero]
  · intro j hj
    have hSep : ε ≤ dist (mark D j) p := by
      by_contra! hn
      exact (hNeighborhood hn) ⟨j,hj,rfl⟩
    have hp' : r < ‖mark D j-p‖ := by
      rw [dist_eq_norm] at hSep
      dsimp only [r]
      linarith
    change 1 < ‖r⁻¹ • (mark D j-p)‖
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_eq_div,lt_div_iff₀ hr,one_mul]
    exact hp'

private theorem identity_old_of_outside_support (D : T ≃ₜ ℂ) (A : ℂ ≃ₜ ℂ)
    (hA : ∀ i, A (mark D i) = mark D i) (K : Set ℂ) (hId : EqOn A id Kᶜ)
    (x : Old) (hx : z D x ∈ Kᶜ) :
    (marked_plane_old_homeomorph P l D A hA) x = x := by
  let E := actual_reference_punctured_plane P l D
  apply E.injective
  apply Subtype.ext
  change z D (marked_plane_old_homeomorph P l D A hA x) = z D x
  rw [show z D (marked_plane_old_homeomorph P l D A hA x) = A (z D x) from
    marked_plane_old_homeomorph_read P l D A hA x]
  exact hId hx

private theorem supported_old_homeomorph_cusp_word
    (D : T ≃ₜ ℂ) (A : ℂ ≃ₜ ℂ) (hA : ∀ i, A (mark D i) = mark D i)
    (K : Set ℂ) (hK : IsCompact K) (hId : EqOn A id Kᶜ)
    (F : ℍ ≃ₜ ℍ) (d : MulAut l.group)
    (hF : ∀ x, π₀ (F x) = marked_plane_old_homeomorph P l D A hA (π₀ x))
    (hD : ∀ (a : l.group) x, F (a • x) = d a • F x) (i : Fin k) :
    ∃ b : l.group, d (peripheralLift R.val l P i.castSucc) =
      b * peripheralLift R.val l P i.castSucc * b⁻¹ := by
  let H := marked_plane_old_homeomorph P l D A hA
  obtain ⟨V,hV,hOthers⟩ := isolate_reference_mark_in_unit_disk P l D i
  let U' : Set T := {q | ‖V (D q)‖ < 1} ∩ {q | ‖V (A (D q))‖ < 1}
  have hOpen' : IsOpen U' :=
    (isOpen_lt (V.continuous.comp D.continuous).norm continuous_const).inter
      (isOpen_lt (V.continuous.comp (A.continuous.comp D.continuous)).norm continuous_const)
  let U : Set Q := Subtype.val '' U'
  have hPlane : IsOpen ({p : Q | p ≠ root}) := isOpen_compl_singleton
  have hU : IsOpen U := hPlane.isOpenEmbedding_subtypeVal.isOpenMap U' hOpen'
  have hc : newPoint l.group (peripheralCuspClass R.val l P i.castSucc) ∈ U := by
    refine ⟨labelInPlane P l i,?_,rfl⟩
    change ‖V (mark D i)‖ < 1 ∧ ‖V (A (mark D i))‖ < 1
    rw [hA,hV,norm_zero]
    norm_num
  have hRead (x : Old) (hx : oldPoint l.group x ∈ U) :
      ‖V (z D x)‖ < 1 ∧ ‖V (A (z D x))‖ < 1 := by
    obtain ⟨q,hq,he⟩ := hx
    change ‖V (D (oldInPlane P l x))‖ < 1 ∧ ‖V (A (D (oldInPlane P l x)))‖ < 1
    rw [← (show q = oldInPlane P l x from Subtype.ext he)]
    exact hq
  let a := peripheralPrimitive R.val l P i.castSucc
  let w := UpperHalfPlane.I
  let path : Path w ((a.val : SL(2,ℝ)) • w) := PathConnectedSpace.somePath _ _
  let G₀ : C(unitInterval,ℍ) := path.toContinuousMap
  have hEnd : G₀ 1 = (a.val : SL(2,ℝ)) • G₀ 0 := by
    change path 1 = (a.val : SL(2,ℝ)) • path 0
    rw [path.target,path.source]
  let f := projectedLoop l.group G₀ a.val hEnd
  obtain ⟨g,hfg,hg⟩ := freelyHomotopic_in_original_cusp_neighborhood l.group
    f G₀ rfl a.val hEnd a 1 1 (by simp) U hU hc
  obtain ⟨G,hG,hGEnd⟩ := exists_lift_of_freelyHomotopic l.group f g hfg G₀ rfl a.val hEnd
  have hFree := actual_marked_plane_local_loop_freelyHomotopic P l D A hA K hK hId i V hV hOthers g
    (fun t => (hRead _ (hg t)).1.le) (fun t => (hRead _ (hg t)).2.le)
  let g' := mapLoop (⟨H,H.continuous⟩ : C(Old,Old)) g
  let G' : C(unitInterval,ℍ) := ⟨F ∘ G,F.continuous.comp G.continuous⟩
  have hG' : π₀ ∘ G' = g'.map := by
    funext t
    exact (hF _).trans (congrArg H (congrFun hG t))
  have hG'End : G' 1 = ((d a.val : l.group) : SL(2,ℝ)) • G' 0 := by
    change F (G 1) = _
    rw [hGEnd]
    exact hD a.val _
  exact conjugate_of_freelyHomotopic l.group g g' hFree G G' hG hG' a.val (d a.val) hGEnd hG'End

/-- Any supported physical plane gluing that fixes the actual marks gives
a genuine positively oriented marked automorphism on the original PSL
reference, and the same map downstairs through the actual cover. -/
theorem original_reference_geometric_marking_of_compact_plane_support
    (D : T ≃ₜ ℂ) (A : ℂ ≃ₜ ℂ) (hA : ∀ i, A (mark D i) = mark D i)
    (K : Set ℂ) (hK : IsCompact K) (hId : EqOn A id Kᶜ) :
    ∃ (d : MulAut (Deck R.val)) (F : ℍ ≃ₜ ℍ),
      GeometricMarkingChange P d ∧
      (∀ x, π₀ (F x) = marked_plane_old_homeomorph P l D A hA (π₀ x)) ∧
      (∀ (b : Deck R.val) x, F ((b : PSL2) • x) = (d b : PSL2) • F x) := by
  let E := actual_reference_punctured_plane P l D
  let H := marked_plane_old_homeomorph P l D A hA
  let C := K ∪ range (mark D)
  have hC : IsCompact C := hK.union (finite_range (mark D)).isCompact
  obtain ⟨B,hB⟩ := (hC.image continuous_norm).bddAbove
  let w : ℂ := ((|B|+1 : ℝ) : ℂ)
  have hw : w ∉ C := by
    intro he
    have h := hB (mem_image_of_mem _ he)
    change ‖w‖ ≤ B at h
    change ‖((|B|+1 : ℝ) : ℂ)‖ ≤ B at h
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)] at h
    linarith only [h,le_abs_self B]
  let y := E.symm ⟨w,fun h => hw (mem_union_right _ h)⟩
  obtain ⟨x,hx⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group y
  have hCoordinate : Continuous (z D) := D.continuous.comp (continuous_oldInPlane P l)
  have hyK : z D y ∈ Kᶜ := by
    change (E y).val ∉ K
    rw [show E y = ⟨w,fun h => hw (mem_union_right _ h)⟩ from E.apply_symm_apply _]
    exact fun h => hw (mem_union_left _ h)
  have hLocal : ∀ᶠ q in 𝓝 (π₀ x), H q = q := by
    rw [hx]
    filter_upwards [(hK.isClosed.isOpen_compl.preimage hCoordinate).mem_nhds hyK] with q hq
    exact identity_old_of_outside_support P l D A hA K hId q hq
  obtain ⟨F,d,_,hNear,hF,hAction⟩ := original_SL_quotient_homeomorph_lift_of_local_id l.group H x hLocal
  let e₁ := l.equivalence.symm.trans (d.trans l.equivalence)
  have hEqui (a : Deck R.val) (v : ℍ) : F ((a : PSL2) • v) = (e₁ a : PSL2) • F v := by
    let a₀ := l.equivalence.symm a
    have hInput : (a : PSL2) • v = (a₀ : SL(2,ℝ)) • v := by
      simpa only [a₀,MulEquiv.apply_symm_apply] using lift_action R.val l a₀ v
    change F ((a : PSL2) • v) = (l.equivalence (d a₀) : PSL2) • F v
    rw [hInput,lift_action R.val l]
    exact hAction a₀ v
  have hLabels : PreservesPeripheralLabels P e₁ := by
    intro j
    have hWords : ∃ u : l.group, d (peripheralLift R.val l P j) =
        u * peripheralLift R.val l P j * u⁻¹ := by
      revert j
      refine Fin.lastCases ?_ (fun i => ?_)
      · let T₀ : Set Q := (Subtype.val ∘ D.symm) '' K
        have hT : IsCompact T₀ := hK.image (continuous_subtype_val.comp D.symm.continuous)
        have hRoot : root ∈ T₀ᶜ := by
          rintro ⟨v,_,he⟩
          exact (D.symm v).property he
        refine original_SLLift_preserves_one_peripheral_germ P l H F d hF hAction
          (Fin.last k) T₀ᶜ hT.isClosed.isOpen_compl hRoot ?_
        intro v hv
        apply identity_old_of_outside_support P l D A hA K hId
        intro hz
        apply hv
        exact ⟨z D v,hz,by change (D.symm (D (oldInPlane P l v))).val = _; rw [D.symm_apply_apply]; rfl⟩
      · exact supported_old_homeomorph_cusp_word P l D A hA K hK hId F d hF hAction i
    obtain ⟨u,hu⟩ := hWords
    refine ⟨l.equivalence u,?_⟩
    change l.equivalence (d (l.equivalence.symm (P.generator j))) = _
    simpa only [map_mul,map_inv,peripheralLift,MulEquiv.apply_symm_apply] using congrArg l.equivalence hu
  exact ⟨e₁,F,⟨hLabels,F,WP.Topology.PlaneIsotopy.isotopicToIdentity_of_eventuallyEq F x hNear,hEqui⟩,hF,hEqui⟩

/-- The actual geometric orbit map needed after the supported relative
Jordan gluing. Both the labelled peripheral words and the unordered
primitive cut word refer to the same original deck automorphism. -/
theorem original_reference_geometric_curve_orbit_of_supported_plane_marking
    (M : WP.V5.Local.WPSource.GeometricMarkingGroup P)
    (D : T ≃ₜ ℂ) (A : ℂ ≃ₜ ℂ) (hA : ∀ i, A (mark D i) = mark D i)
    (K : Set ℂ) (hK : IsCompact K) (hId : EqOn A id Kᶜ)
    (a b : Deck R.val) (p q : C(ℝ,ℍ))
    (hp : ∀ t, p (t+1) = (a : PSL2) • p t)
    (hq : ∀ t, q (t+1) = (b : PSL2) • q t)
    (C : sphere (0:ℂ) 1 ≃ₜ sphere (0:ℂ) 1)
    (hMatch : ∀ (t : unitInterval) (u : ℝ), C (circleParam (t:ℝ)) = circleParam u →
      marked_plane_old_homeomorph P l D A hA (π₀ (p (t:ℝ))) =
        π₀ (q u)) :
    ∃ d : M.geometricAut, pslConjugateOrInverse (d.val a) b := by
  obtain ⟨d,F,hGeom,hF,hAction⟩ := original_reference_geometric_marking_of_compact_plane_support P l D A hA K hK hId
  have hPSL (t : unitInterval) (u : ℝ) (hu : C (circleParam (t:ℝ)) = circleParam u) :
      projection R.val (F (p (t:ℝ))) =
        projection R.val (q u) :=
    congrArg (liftHomeomorph R.val l) ((hF _).trans (hMatch t u hu))
  exact ⟨⟨d,(M.geometric_mem d).mpr hGeom⟩,
    original_reference_curve_word_orbit_of_circle_reparametrization R.val l a b p q hp hq F d hAction C hPSL⟩

end WP.V5.Local.BorderedSource
