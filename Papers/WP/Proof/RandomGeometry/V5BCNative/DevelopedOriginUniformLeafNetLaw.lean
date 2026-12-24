import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginUniformLeafNet
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginLeafNetLift
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourSmallAngleLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCContourAssembly

/-! The original strict finite law supplies the actual uniform small-net
field of the compact and measured Brownian limit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Filter ProbabilityTheory Asymptotics Real
open scoped MatrixGroups UpperHalfPlane ENNReal Topology unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC

open Common CyclicReroot FirstCut WP.V5.Brownian WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType

local instance leafNetLawCanonicalDiscrete (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    DiscreteTopology (finiteStrictLift F t).group :=
  WP.V5.Stage1.CoherentLift.classicalLift_discrete _ (finiteCofiniteGroup F t).val.property.2

local instance leafNetLawCanonicalFree (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    IsCancelSMul (finiteStrictLift F t).group ℍ :=
  WP.V5.Stage1.CoherentLift.classicalLift_free _ (finiteCofiniteGroup F t).val.property.2

local instance leafNetLawCanonicalCuspFinite (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    Fintype (ParabolicCuspClass (finiteStrictLift F t).group) := by
  let : Finite (ParabolicCuspClass (finiteStrictLift F t).group) :=
    finite_parabolicCuspClass _ (finiteStrictLift_area_ne_top F t)
  exact Fintype.ofFinite _

private def originalLeafNetRadius (n : ℕ) : ℝ :=
  2*(2*Real.log ((n:ℝ)+1)+10+Real.log (2*Real.pi*((n:ℝ)+1))) +
    ((2*(originalContourBranchCutoff n:ℝ)+6)*(2*Real.log (Real.pi/originalContourAngleCutoff n))+1)

theorem original_contour_angle_cutoff_log_nonneg (n : ℕ) :
    0 ≤ Real.log (Real.pi/originalContourAngleCutoff n) := by
  let x := (n:ℝ)+1
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hAngle : Real.pi/originalContourAngleCutoff n = x^3 := by
    change Real.pi/(Real.pi/x^3) = x^3
    field_simp [Real.pi_ne_zero,hx'.ne']
  rw [hAngle]
  exact Real.log_nonneg (one_le_pow₀ hx)

private theorem originalLeafNetRadius_nonneg (n : ℕ) : 0 ≤ originalLeafNetRadius n := by
  have hX : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hP : 1 ≤ 2*Real.pi*((n:ℝ)+1) := by
    have hPi : 1 ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
    simpa only [one_mul] using mul_le_mul hPi hX zero_le_one (show 0 ≤ 2*Real.pi by positivity)
  have hLog := Real.log_nonneg hX
  have hLogP := Real.log_nonneg hP
  have hAngle := original_contour_angle_cutoff_log_nonneg n
  unfold originalLeafNetRadius
  positivity

private theorem originalLeafNetRadius_scaled_tendsto :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^(-(1/4):ℝ)*originalLeafNetRadius n) atTop (𝓝 0) := by
  let x (n : ℕ) := (n:ℝ)+1
  let s (n : ℕ) := (x n)^(-(1/4):ℝ)
  have hx (n : ℕ) : 0 < x n := by dsimp only [x]; positivity
  have hxInf : Tendsto x atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hs : Tendsto s atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp hxInf
  have hLog : Tendsto (fun n => s n * Real.log (x n)) atTop (𝓝 0) := by
    apply ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp hxInf).congr
    intro n
    change Real.log (x n)/((x n)^(1/4:ℝ)) = (x n)^(-(1/4:ℝ))*Real.log (x n)
    rw [Real.rpow_neg (hx n).le,div_eq_mul_inv,mul_comm]
  have h := ((hLog.const_mul (6:ℝ)).add (hs.mul_const (20+2*Real.log (2*Real.pi)))).add
    original_contour_clipped_path_error_tendsto
  simp only [mul_zero,zero_mul,add_zero] at h
  apply h.congr
  intro n
  change 6*(s n*Real.log (x n))+s n*(20+2*Real.log (2*Real.pi))+
    s n*((2*(originalContourBranchCutoff n:ℝ)+6)*(2*Real.log (Real.pi/originalContourAngleCutoff n))+1) =
    s n * originalLeafNetRadius n
  unfold originalLeafNetRadius
  change _ = s n*(2*(2*Real.log (x n)+10+Real.log (2*Real.pi*x n))+_)
  rw [Real.log_mul (by positivity : (2:ℝ)*Real.pi ≠ 0) (hx n).ne']
  ring

/-- The actual finite contour has the original size, no small corner
angle and no long extremal branch. These are the same events used in
the red-path size estimates. -/
def OriginalFiniteContourPathGood (n : ℕ) (t : StrictFiniteTree 0) : Prop :=
  2 ≤ n ∧ t.val.1.numLeaves = n ∧
    t.val ∉ originalContourSmallAngleEvent (originalContourAngleCutoff n) ∧
    ¬ originalContourBranchCutoff n ≤ maxExtremeBranchLength (decode t.val.1 t.val.2)

/-- The same genuine finite probability bound for arbitrary cofinal
sizes, with the null size exception and both physical path bad events. -/
theorem original_finite_contour_path_good_in_probability
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n, 0 < size n → (P n).map (tree n) = strictFiniteBCTreeLaw (size n)) :
    Tendsto (fun n => P n {w | ¬OriginalFiniteContourPathGood (size n) (tree n w)}) atTop (𝓝 0) := by
  let A (n : ℕ) : Set (Ω n) := {w | (tree n w).val ∈ originalContourSmallAngleEvent (originalContourAngleCutoff (size n))}
  let C (n : ℕ) : Set (Ω n) := {w | originalContourBranchCutoff (size n) ≤
    maxExtremeBranchLength (decode (tree n w).val.1 (tree n w).val.2)}
  let K (n : ℕ) : Kernel (Ω n) Unit := Kernel.const _ (Measure.dirac ())
  let (n : ℕ) : IsMarkovKernel (K n) := inferInstanceAs (IsMarkovKernel (Kernel.const (Ω n) (Measure.dirac ())))
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (measurable_subtype_coe.comp (hTree n)) (measurableSet_originalContourSmallAngleEvent _)
  have hC (n : ℕ) : MeasurableSet (C n) :=
    measurableSet_le measurable_const
      (measurable_finiteContour_maxExtremeBranchLength.comp (measurable_subtype_coe.comp (hTree n)))
  have hMarg (n : ℕ) (E : Set (Ω n)) (hE : MeasurableSet E) :
      (P n ⊗ₘ K n) (Prod.fst ⁻¹' E) = P n E := by
    rw [show Prod.fst ⁻¹' E = E ×ˢ (univ : Set Unit) by ext; simp,
      Measure.compProd_apply_prod hE MeasurableSet.univ]
    simp only [measure_univ,lintegral_const,one_mul,Measure.restrict_apply_univ]
  have hAngle : Tendsto (fun n => P n (A n)) atTop (𝓝 0) :=
    (original_strictFiniteTree_small_angle_joint_mass_vanishes_along_sizes P size hSizes tree hTree hLaw K).congr (fun n => hMarg n (A n) (hA n))
  have hBranch : Tendsto (fun n => P n (C n)) atTop (𝓝 0) :=
    (original_strictFiniteTree_max_extreme_branch_joint_mass_vanishes_along_sizes P size hSizes tree hTree hLaw K).congr
      (fun n => hMarg n (C n) (hC n))
  let good (n : ℕ) : Set (Ω n) := {w | OriginalFiniteContourPathGood (size n) (tree n w)}
  have hGood : Tendsto (fun n => P n (good n)ᶜ) atTop (𝓝 0) := by
    have hTotal : Tendsto (fun n => P n (A n)+P n (C n)) atTop (𝓝 0) := by simpa only [add_zero] using hAngle.add hBranch
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTotal
      (Filter.Eventually.of_forall (fun _ => bot_le)) ?_
    filter_upwards [hSizes.eventually (eventually_ge_atTop (2:ℕ))] with n hn
    have hSize' : ∀ᵐ t ∂(P n).map (tree n), t.val.1.numLeaves = size n := by
      rw [hLaw n (by omega)]
      exact strict_bc_tree_ae_actual_size (size n) (by omega)
    have hSize : ∀ᵐ w ∂P n, (tree n w).val.1.numLeaves = size n := ae_of_ae_map (hTree n).aemeasurable hSize'
    have hEq : P n (good n)ᶜ = P n (A n ∪ C n) := by
      apply measure_congr
      filter_upwards [hSize] with w hw
      apply propext
      change (¬ (2 ≤ size n ∧ (tree n w).val.1.numLeaves = size n ∧ w ∉ A n ∧ w ∉ C n)) ↔
        w ∈ A n ∨ w ∈ C n
      by_cases h : w ∈ A n <;> simp [hn,hw,h]
    rw [hEq]
    exact measure_union_le _ _
  exact hGood

/-- Both actual bad events vanish on the strict finite source. Thus
there is a uniformly small net of the actual canonical clipped
surface using precisely the ordinary leaf representatives of its
original contour. The same constructed visit phases may be reused
in the area and nearest-time statements. -/
theorem actualFiniteContourLeaf_net_in_probability_of_open_windows_along_sizes
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop)
    (F : ClassicalFiniteGeometrySource)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n, 0 < size n → (P n).map (tree n) = strictFiniteBCTreeLaw (size n))
    (f : StrictFiniteTree 0 → ContourCornerTag → ℝ) (hZero : ∀ t, f t none = 0)
    (hVisit : ∀ (t : StrictFiniteTree 0) (_ : 2 ≤ t.val.1.numLeaves),
      let R := F.realize t
      let D := (finiteContourOppositeVisits t.val).length
      let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
      x D = 1 ∧ ∀ i : Fin D, let q := finiteOppositeVisitAt t.val i
        ∃ (v w : Vertex (.inl t.val)) (δ : R.cusps.lift.group),
          v.val = tagParent q.1 ∧ w.val = some q.1 ∧
          AdjacentSides (.inl t.val) v (tagParentSide q.1) w 0 ∧
          finiteOriginOpenVisitOccupied t R v w 1 δ (x i.val) (x (i.val+1))) :
    let l (n : ℕ) (w : Ω n) := finiteStrictLift F (tree n w)
    let s (n : ℕ) := (((size n+1 : ℕ) : ℝ))^(-(1/4:ℝ))
    let X (n : ℕ) (w : Ω n) := range (originalSphereUnitCuspProjection (l n w).group)
    ∃ η : ∀ n, Ω n → ℝ, (∀ n w, 0 ≤ η n w) ∧
      (∀ n w (x : WP.Geometry.HyperbolicModel.OrbitSurface (l n w).group), x ∈ X n w →
        ∃ t, s n * dist x (WP.Geometry.HyperbolicModel.OrbitSurface.projection (l n w).group
          (actualFiniteContourLeaf (size n) (tree n w) t)) ≤ η n w) ∧
      ∀ ε > 0, Tendsto (fun n => P n {w | ε < η n w}) atTop (𝓝 0) := by
  intro l s X
  let good (n : ℕ) : Set (Ω n) := {w | OriginalFiniteContourPathGood (size n) (tree n w)}
  have hGood : Tendsto (fun n => P n (good n)ᶜ) atTop (𝓝 0) :=
    original_finite_contour_path_good_in_probability P size hSizes tree hTree hLaw
  apply actualFiniteContourLeaf_uniform_net_in_probability_along_sizes P size F tree
    (fun n => originalLeafNetRadius (size n)) (fun n => originalLeafNetRadius_nonneg (size n)) good hGood
    (by simpa only [Nat.cast_add,Nat.cast_one,Function.comp_def] using originalLeafNetRadius_scaled_tendsto.comp hSizes)
  intro n w hw x hx
  let t := tree n w
  obtain ⟨hn,hSize,hAngle',hBranch'⟩ := hw
  change t.val.1.numLeaves = size n at hSize
  have hN : 2 ≤ t.val.1.numLeaves := by rw [hSize]; exact hn
  have hAngles := actual_vertexAngles_ge_of_not_small (originalContourAngleCutoff (size n)) t.val hAngle'
  obtain ⟨hOne,hVisits⟩ := hVisit t hN
  have hRadius := finiteOrigin_core_leaf_representatives_net_of_open_windows F f t hN (hZero t)
    (originalContourAngleCutoff (size n)) (originalContourAngleCutoff_pos (size n)) hAngles hOne hVisits
  have hAtom : maxExtremeBranchLength (decode t.val.1 t.val.2) ≤ originalContourBranchCutoff (size n) :=
    (lt_of_not_ge hBranch').le
  have hScale (z : ℍ) (hz : finiteOriginUnitCuspDepth F t z = 0) :
      let R := F.realize t
      letI : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
      let q := WP.Geometry.HyperbolicModel.OrbitSurface.projection R.cusps.lift.group
      ∃ j : Fin (t.val.1.numLeaves+1),
        dist (q z) (q (finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t j))) ≤
          originalLeafNetRadius (size n) := by
    intro R q
    let : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
    obtain ⟨j,hj⟩ := hRadius z hz
    refine ⟨j,hj.trans ?_⟩
    have hBound := mul_le_mul_of_nonneg_right
      (show 2*(maxExtremeBranchLength (decode t.val.1 t.val.2):ℝ)+6 ≤
        2*(originalContourBranchCutoff (size n):ℝ)+6 by linarith only [(Nat.cast_le (α:=ℝ)).mpr hAtom])
      (show 0 ≤ 2*Real.log (Real.pi/originalContourAngleCutoff (size n)) from
        mul_nonneg (by norm_num) (original_contour_angle_cutoff_log_nonneg (size n)))
    have hn' : 0 < (size n:ℝ) := Nat.cast_pos.mpr (by omega)
    have hX : (size n:ℝ) ≤ (size n:ℝ)+1 := le_add_of_nonneg_right zero_le_one
    have hLog := Real.log_le_log hn' hX
    have hLog' := Real.log_le_log (by positivity : 0 < 2*Real.pi*(size n:ℝ))
      (mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 2*Real.pi))
    unfold originalLeafNetRadius
    rw [hSize]
    linarith only [hBound,hLog,hLog']
  obtain ⟨τ,hτ⟩ := actualFiniteContourLeaf_net_of_atlas_depth_zero F t (originalLeafNetRadius (size n)) hScale x hx
  exact ⟨τ,by simpa only [hSize] using hτ⟩


/-- The natural-size form of the original strict leaf net. -/
theorem actualFiniteContourLeaf_net_in_probability_of_open_windows
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (F : ClassicalFiniteGeometrySource)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n > 0, (P n).map (tree n) = strictFiniteBCTreeLaw n)
    (f : StrictFiniteTree 0 → ContourCornerTag → ℝ) (hZero : ∀ t, f t none = 0)
    (hVisit : ∀ (t : StrictFiniteTree 0) (_ : 2 ≤ t.val.1.numLeaves),
      let R := F.realize t
      let D := (finiteContourOppositeVisits t.val).length
      let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
      x D = 1 ∧ ∀ i : Fin D, let q := finiteOppositeVisitAt t.val i
        ∃ (v w : Vertex (.inl t.val)) (δ : R.cusps.lift.group),
          v.val = tagParent q.1 ∧ w.val = some q.1 ∧
          AdjacentSides (.inl t.val) v (tagParentSide q.1) w 0 ∧
          finiteOriginOpenVisitOccupied t R v w 1 δ (x i.val) (x (i.val+1))) :
    let l (n : ℕ) (w : Ω n) := finiteStrictLift F (tree n w)
    let s (n : ℕ) := (((n+1 : ℕ) : ℝ))^(-(1/4:ℝ))
    let X (n : ℕ) (w : Ω n) := range (originalSphereUnitCuspProjection (l n w).group)
    ∃ η : ∀ n, Ω n → ℝ, (∀ n w, 0 ≤ η n w) ∧
      (∀ n w (x : WP.Geometry.HyperbolicModel.OrbitSurface (l n w).group), x ∈ X n w →
        ∃ t, s n * dist x (WP.Geometry.HyperbolicModel.OrbitSurface.projection (l n w).group
          (actualFiniteContourLeaf n (tree n w) t)) ≤ η n w) ∧
      ∀ ε > 0, Tendsto (fun n => P n {w | ε < η n w}) atTop (𝓝 0) := by
  exact actualFiniteContourLeaf_net_in_probability_of_open_windows_along_sizes P id tendsto_id F tree hTree hLaw
    f hZero hVisit

end WP.V5.Brownian.BC
