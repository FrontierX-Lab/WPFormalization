import Papers.WP.Proof.Geometry.CompactGHPMetric.ClosedSubspace
import Papers.WP.Proof.Geometry.CompactProperContinuity.Functor

/-! Measured compact exhaustion in the local GHP topology of a fixed
proper space. Both radial masses are restrictions of one original measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace WP.V5.MeasuredGeometry
open CompactGlobal CompactProper

def properMeasuredCompactSubspace (P : ProperPointedMeasured) (K : Set P)
    (hK : IsCompact K) (hRoot : P.root ∈ K) : CompactPointedMeasured where
  Carrier := K
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := ⟨P.root,hRoot⟩
  measure := P.measure.comap Subtype.val
  compact := isCompact_iff_compactSpace.mp hK
  finite := by
    constructor
    rw [comap_subtype_coe_apply hK.isClosed.measurableSet,image_univ,Subtype.range_coe]
    exact hK.measure_lt_top

private theorem map_two_subtype_comap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (U V : Set X) (hU : MeasurableSet U) (hV : MeasurableSet V) :
    ((μ.comap (Subtype.val : U → X)).comap
      (Subtype.val : ↥((Subtype.val : U → X) ⁻¹' V) → U)).map
      ((Subtype.val : U → X) ∘ Subtype.val) = μ.restrict (V ∩ U) := by
  rw [← Measure.map_map measurable_subtype_coe measurable_subtype_coe,
    map_comap_subtype_coe (measurable_subtype_coe hV),
    ← Measure.restrict_map measurable_subtype_coe hV,map_comap_subtype_coe hU,
    Measure.restrict_restrict hV]

private theorem subspace_closedBall_class (P : ProperPointedMeasured) (K : Set P)
    (hK : IsCompact K) (hRoot : P.root ∈ K) (r : ℝ≥0) :
    let X := P.closedBall r
    let Y := properMeasuredCompactSubspace P K hK hRoot
    let T : Set X := {x | x.val ∈ K}
    let hT : IsClosed T := hK.isClosed.preimage continuous_subtype_val
    toCompactGHP (Y.toProper.closedBall r) =
      toCompactGHP (measuredCompactSubspace X T hT hRoot) := by
  intro X Y T hT
  let B := closedBall P.root (r : ℝ)
  let U := (Subtype.val : K → P) ⁻¹' B
  let V := (Subtype.val : B → P) ⁻¹' K
  let e : U ≃ᵢ V :=
    { toEquiv := {
        toFun := fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩
        invFun := fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      isometry_toFun := Isometry.of_dist_eq (fun _ _ => rfl) }
  apply Quot.sound
  refine ⟨e,rfl,?_⟩
  let f : V → P := (Subtype.val : B → P) ∘ Subtype.val
  have hF : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet).comp
      (MeasurableEmbedding.subtype_coe (measurable_subtype_coe hK.isClosed.measurableSet))
  change (((P.measure.comap (Subtype.val : K → P)).comap (Subtype.val : U → K)).map e) =
    (P.measure.comap (Subtype.val : B → P)).comap (Subtype.val : V → B)
  apply hF.map_injective
  rw [Measure.map_map hF.measurable e.continuous.measurable]
  change ((P.measure.comap (Subtype.val : K → P)).comap (Subtype.val : U → K)).map
      ((Subtype.val : K → P) ∘ Subtype.val) =
    ((P.measure.comap (Subtype.val : B → P)).comap (Subtype.val : V → B)).map
      ((Subtype.val : B → P) ∘ Subtype.val)
  rw [map_two_subtype_comap P.measure K B hK.isClosed.measurableSet isClosed_closedBall.measurableSet,
    map_two_subtype_comap P.measure B K isClosed_closedBall.measurableSet hK.isClosed.measurableSet,
    inter_comm]

private theorem measurableSubspace_ball_tendsto (P : ProperPointedMeasured)
    (K : ℕ → Set P) (hK : ∀ n, IsCompact (K n)) (hMono : Monotone K)
    (hRoot : ∀ n, P.root ∈ K n) (hDense : Dense (⋃ n, K n))
    (hFull : P.measure (⋃ n, K n)ᶜ = 0)
    (r : ℝ≥0) (hInward : closedBall P.root (r : ℝ) ⊆ closure (ball P.root (r : ℝ))) :
    Tendsto (fun n => compactGHP
      ((properMeasuredCompactSubspace P (K n) (hK n) (hRoot n)).toProper.closedBall r).toPointedMeasured
      (P.closedBall r).toPointedMeasured) atTop (𝓝 0) := by
  let X := P.closedBall r
  let T (n : ℕ) : Set X := {x | x.val ∈ K n}
  let hT (n : ℕ) : IsClosed (T n) := (hK n).isClosed.preimage continuous_subtype_val
  have hClose (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ x : X, ∃ y : T n, dist x y.val < ε/2 := by
    obtain ⟨m,c,assign,_,_,hNear⟩ := exists_borel_finite_net X.root (by positivity : 0 < ε/4)
    have hWitness (i : Fin (m+1)) : ∃ n : ℕ, ∃ y : T n, dist (c i) y.val < ε/4 := by
      have hPic : (c i).val ∈ closure (ball P.root (r : ℝ)) := hInward (c i).property
      have hNb : (ball P.root (r : ℝ) ∩ ball (c i).val (ε/4)).Nonempty := by
        rw [inter_comm]
        exact mem_closure_iff_nhds.mp hPic _ (ball_mem_nhds _ (by positivity))
      obtain ⟨z,hzK,hzO⟩ := hDense.exists_mem_open
        (isOpen_ball.inter isOpen_ball) hNb
      obtain ⟨n,hn⟩ := mem_iUnion.mp hzK
      exact ⟨n,⟨⟨z,ball_subset_closedBall hzO.1⟩,hn⟩,by
        rw [dist_comm]; exact hzO.2⟩
    choose N y hy using hWitness
    refine eventually_atTop.mpr ⟨Finset.univ.sup N,?_⟩
    intro n hn x
    let i := assign x
    have hLe : N i ≤ n := (Finset.le_sup (f := N) (Finset.mem_univ i)).trans hn
    refine ⟨⟨(y i).val,hMono hLe (y i).property⟩,?_⟩
    exact (dist_triangle x (c i) (y i).val).trans_lt (by linarith [hNear x,hy i])
  have hAnti : Antitone (fun n => (T n)ᶜ) := by
    intro m n hmn
    exact compl_subset_compl.mpr (fun x hx => hMono hmn hx)
  have hNull : X.measure (⋂ n, (T n)ᶜ) = 0 := by
    have hSet : (⋂ n, (T n)ᶜ) = (Subtype.val : X → P) ⁻¹' (⋃ n, K n)ᶜ := by
      ext x
      simp only [mem_iInter,mem_compl_iff,mem_preimage,mem_iUnion,not_exists,T,mem_ofPred_eq]
    rw [hSet]
    have hU : MeasurableSet (⋃ n, K n)ᶜ :=
      (MeasurableSet.iUnion (fun n => (hK n).isClosed.measurableSet)).compl
    change (P.measure.comap (Subtype.val : X → P)) _ = _
    rw [comap_subtype_coe_apply isClosed_closedBall.measurableSet]
    exact measure_mono_null (image_preimage_subset _ _) hFull
  have hMass := tendsto_measure_iInter_atTop (μ := X.measure)
    (fun n => ((hT n).measurableSet.compl).nullMeasurableSet)
    hAnti ⟨0,measure_ne_top _ _⟩
  rw [hNull] at hMass
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun n => ha.trans_le (compact_ghp_nonneg _ _)),?_⟩
  intro ε hε
  have hδ : 0 < ε/6 := by positivity
  have hMass' := hMass.eventually (gt_mem_nhds (by positivity : 0 < ENNReal.ofReal (ε/6)))
  filter_upwards [hClose _ hδ,hMass'] with n hn hm
  let Y := (properMeasuredCompactSubspace P (K n) (hK n) (hRoot n)).toProper.closedBall r
  let W := measuredCompactSubspace X (T n) (hT n) (hRoot n)
  have he : toCompactGHP Y = toCompactGHP W := subspace_closedBall_class P (K n) (hK n) (hRoot n) r
  have hcost : compactGHP Y.toPointedMeasured X.toPointedMeasured =
      compactGHP X.toPointedMeasured W.toPointedMeasured := by
    calc
      _ = compactGHPDistance (toCompactGHP Y) (toCompactGHP X) :=
        (CompactGHPQuotient.representative_inf_eq Y X).symm
      _ = compactGHPDistance (toCompactGHP X) (toCompactGHP W) := by
        rw [he]
        let : MetricSpace CompactGHP := compactClassMetric
        rw [← compactClassMetric_dist,← compactClassMetric_dist]
        exact dist_comm _ _
      _ = _ := CompactGHPQuotient.representative_inf_eq X W
  rw [hcost]
  exact (compactGHP_measuredCompactSubspace_le X (T n) (hT n) (hRoot n) hδ hn hm.le).trans_lt
    (by linarith)

/-- Increasing compact physical subspaces with dense union and full
measure converge in local measured GHP to the original proper space. -/
theorem tendsto_properMeasuredCompactSubspace (P : ProperPointedMeasured)
    (K : ℕ → Set P) (hK : ∀ n, IsCompact (K n)) (hMono : Monotone K)
    (hRoot : ∀ n, P.root ∈ K n) (hDense : Dense (⋃ n, K n)) (hFull : P.measure (⋃ n, K n)ᶜ = 0) :
    Tendsto (fun n => toProperGHP (properMeasuredCompactSubspace P (K n) (hK n) (hRoot n)).toProper)
      atTop (𝓝 (toProperGHP P)) := by
  let Yn (n : ℕ) := (properMeasuredCompactSubspace P (K n) (hK n) (hRoot n)).toProper
  let : MetricSpace ProperGHP := properClassMetric
  have hBalls : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun n => compactGHP ((Yn n).closedBall r.toNNReal).toPointedMeasured
        (P.closedBall r.toNNReal).toPointedMeasured) atTop (𝓝 0) := by
    obtain ⟨E,hE,hClosed⟩ := closure_ball_eq_closedBall_except_countable P.root
    have hAE : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), r ∉ E := by
      apply ae_iff.mpr
      simpa only [not_not,Set.ofPred_mem_eq] using hE.measure_zero (volume.restrict (Ioi (0 : ℝ)))
    filter_upwards [hAE,ae_restrict_mem measurableSet_Ioi] with r hr hPos
    apply measurableSubspace_ball_tendsto P K hK hMono hRoot hDense hFull
    rw [Real.coe_toNNReal r (le_of_lt hPos),hClosed r hr]
  have hLim := ProperCosts.ball_ghp_integral_tendsto_zero Yn P hBalls
  apply tendsto_iff_dist_tendsto_zero.mpr
  convert hLim using 1
  funext n
  change localGHPDistance (toProperGHP (Yn n)) (toProperGHP P) = localGHP (Yn n) P
  exact ProperZero.properGHP_representative_inf_eq (Yn n) P

end WP.V5.MeasuredGeometry
