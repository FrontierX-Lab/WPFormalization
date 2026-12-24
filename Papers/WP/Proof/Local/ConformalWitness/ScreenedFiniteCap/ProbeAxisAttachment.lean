import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.AttachedShortWaist
import Papers.WP.Proof.Geometry.ActualCutCollarSide.ActualSimpleCollarAxisAvoidance
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SeparationBorel

/-! A true interior probe lying in the embedded standard waist tube
has the designated whole waist lift on its own side's frontier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordGraphBorel
open WP.V5.Stage1 WP.V5.Stage1.FermiCollar WP.V5.Stage1.CyclicMetric WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.AxisIntersection
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FreeLoops

private theorem boundary_of_half_strip_component (e : ℍ ≃ₜ ℝ × ℝ)
    (T : Set ℍ) (x : ℍ) (w : ℝ)
    (hx : 0 < (e x).1) (hxw : (e x).1 < w)
    (hAxis : ∀ z : ℍ, (e z).1 = 0 → z ∈ T)
    (hOwn : ∀ z : ℍ, |(e z).1| < w → (e z).1 ≠ 0 → z ∉ T) :
    {u : ℍ | (e u).1 = 0} ⊆ frontier (closure (connectedComponentIn Tᶜ x)) := by
  let W := connectedComponentIn Tᶜ x
  let A := e.symm '' (Ioo 0 w ×ˢ (univ : Set ℝ))
  let B := e.symm '' (Ioo (-w) 0 ×ˢ (univ : Set ℝ))
  have hw : 0 < w := hx.trans hxw
  have hxA : x ∈ A := ⟨e x,⟨⟨hx,hxw⟩,mem_univ _⟩,e.symm_apply_apply x⟩
  have hA : A ⊆ Tᶜ := by
    rintro z ⟨q,⟨hq,_⟩,rfl⟩
    apply hOwn
    · rw [e.apply_symm_apply,abs_of_pos hq.1]
      exact hq.2
    · rw [e.apply_symm_apply]
      exact hq.1.ne'
  have hPreA : IsPreconnected A :=
    ((convex_Ioo 0 w).prod (convex_univ : Convex ℝ (univ : Set ℝ))).isPreconnected.image _
      e.symm.continuous.continuousOn
  have hAW : A ⊆ W := hPreA.subset_connectedComponentIn hxA hA
  have hxW : x ∈ W := hAW hxA
  have hW : W ⊆ {z : ℍ | 0 ≤ (e z).1} := by
    intro z hz
    by_contra hz'
    change ¬0 ≤ (e z).1 at hz'
    have hIV := isPreconnected_connectedComponentIn.intermediate_value hz hxW
      e.continuous.fst.continuousOn (show (0:ℝ) ∈ Icc (e z).1 (e x).1 from ⟨(lt_of_not_ge hz').le,hx.le⟩)
    obtain ⟨y,hy,hyy⟩ := hIV
    exact (connectedComponentIn_subset _ _ hy) (hAxis y hyy)
  have hW' : closure W ⊆ {z : ℍ | 0 ≤ (e z).1} :=
    closure_minimal hW (isClosed_le continuous_const e.continuous.fst)
  have hB : B ⊆ (closure W)ᶜ := by
    rintro z ⟨q,⟨hq,_⟩,rfl⟩ hz
    have h := hW' hz
    change 0 ≤ (e (e.symm q)).1 at h
    rw [e.apply_symm_apply] at h
    exact (not_lt_of_ge h) hq.2
  intro u hu
  change (e u).1 = 0 at hu
  have huA : u ∈ closure A := by
    change u ∈ closure (e.symm '' (Ioo 0 w ×ˢ (univ : Set ℝ)))
    rw [← e.symm.image_closure,closure_prod_eq,closure_Ioo hw.ne,closure_univ]
    exact ⟨e u,⟨⟨hu.ge,hu ▸ hw.le⟩,mem_univ _⟩,e.symm_apply_apply u⟩
  have huB : u ∈ closure B := by
    change u ∈ closure (e.symm '' (Ioo (-w) 0 ×ˢ (univ : Set ℝ)))
    rw [← e.symm.image_closure,closure_prod_eq,closure_Ioo (neg_lt_zero.mpr hw).ne,closure_univ]
    exact ⟨e u,⟨⟨hu ▸ (neg_lt_zero.mpr hw).le,hu.le⟩,mem_univ _⟩,e.symm_apply_apply u⟩
  refine ⟨subset_closure ((closure_mono hAW) huA),?_⟩
  have h := (closure_mono hB) huB
  rwa [closure_compl] at h

/-- For a genuine simple waist, a probe close enough to its actual
lift selects an adjacent side. Every point of that lift is attached. -/
theorem axis_attached_to_side_of_standard_collar_probe (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1))
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hs : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (hClose : infDist p.val.2 (axisSet p.val.1.2) <
      Real.arsinh (1/Real.sinh (pslWaistLength p.val.1.2/2))) :
    axisSet p.val.1.2 ⊆ frontier (closure (waistLiftSide p)) := by
  classical
  let Γ := p.val.1.1
  let a := p.val.1.2
  let Δ := l.group
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_free (Deck Γ) l
  let b := l.equivalence.symm (⟨a,hp.1⟩ : Deck Γ)
  have hb : (l.equivalence b : PSL2) = a := by simp only [b,MulEquiv.apply_symm_apply]
  have hAx : 2 < |Matrix.trace (b : SL(2,ℝ)).val| := by
    have he := (l.projects b).trans hb
    exact (isAxial_mk_iff _).mp (he ▸ p.property.2.1)
  have hBprim : IsPrimitiveIn Γ.val.group (l.equivalence b : PSL2) := hb ▸ hp
  let U := primitiveAxis Δ b hAx ((CoherentLift.primitiveIn_iff (Deck Γ) l b).mp hBprim).2
  have hMove (s : ℝ) : a • U.axis s = U.axis (s+U.period) := by
    rw [← hb,CoherentLift.lift_action]
    exact hyperbolicAxis_translates _ _ _
  have hLine : axisSet a = range U.axis :=
    axisSet_eq_range a U.axis U.isometry U.period U.period_pos hMove
  have hP : pslWaistLength a = U.period :=
    pslWaistLength_eq_period a U.axis U.isometry U.period U.period_pos hMove
  have hInj : InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ ∘ U.axis)
      (Ico 0 U.period) := by
    intro s hs₁ t ht he
    obtain ⟨g,hg⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff Δ _ _).mp he
    apply (hasSimpleWaistTrace_iff_proj_injective Γ a hp.1 U.axis U.isometry U.period U.period_pos hMove).mp hs hs₁ ht
    exact (projection_eq_iff Γ _ _).mpr ⟨l.equivalence g,
      (CoherentLift.lift_action (Deck Γ) l g _).trans hg⟩
  let C := axialFermiChart b hAx
  let w := Real.arsinh (1/Real.sinh (translationLength b/2))
  have hRad (z : ℍ) : infDist z (axisSet a) = |(C z).1| := by
    rw [hLine]
    exact actual_upstairs_distance_Fermi b hAx z
  have hZero (z : ℍ) : (C z).1 = 0 ↔ z ∈ axisSet a := by
    rw [← abs_eq_zero,← hRad]
    have hNonempty : (axisSet a).Nonempty := hLine.symm ▸ range_nonempty _
    have hClosed : IsClosed (axisSet a) :=
      isClosed_axisSet_graph.preimage (continuous_const.prodMk continuous_id)
    exact (mem_closure_iff_infDist_zero hNonempty).symm.trans (by rw [hClosed.closure_eq])
  have hOwn (z : ℍ) (hz : |(C z).1| < w) (hz0 : (C z).1 ≠ 0) :
      z ∉ translatedAxis Γ a := by
    intro h
    have h' := (projection_mem_trace_iff Γ a z).mpr h
    obtain ⟨v,hv,hvEq⟩ := h'
    obtain ⟨g,hg⟩ := (projection_eq_iff Γ _ _).mp hvEq
    let g' := l.equivalence.symm g
    have hg' : (g' : SL(2,ℝ)) • v = z := by
      rw [← CoherentLift.lift_action (Deck Γ) l g' v]
      rw [show l.equivalence g' = g from l.equivalence.apply_symm_apply g]
      exact hg
    have hEnd := primitiveLift_endpoints Δ U
    change primitiveLift Δ U 1 = ((deckEquiv Δ).symm (deckEquiv Δ b) : SL(2,ℝ)) •
      primitiveLift Δ U 0 at hEnd
    rw [MulEquiv.symm_apply_apply] at hEnd
    exact actual_simple_collar_not_axis Δ (primitiveLoop Δ U)
      (primitiveLoop_simple_of_period_inj Δ U hInj) (primitiveLift Δ U) (fun _ => rfl)
      b hEnd hAx z hz hz0
      ⟨v,hLine ▸ hv,(WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff Δ _ _).mpr ⟨g',hg'⟩⟩
  let x := p.val.2
  have hx : (C x).1 ≠ 0 := by
    intro hz
    exact p.property.2.2 (mem_iUnion.mpr ⟨1,x,(hZero x).mp hz,by
      simp only [Subgroup.coe_one,one_smul,x]⟩)
  have hxw : |(C x).1| < w := by
    rw [← hRad]
    have h := hClose
    change infDist x (axisSet a) < _ at h
    rw [hP] at h
    exact h
  let e : ℍ ≃ₜ ℝ × ℝ :=
    if 0 < (C x).1 then C else
      C.trans ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ))
  have hAbs (z : ℍ) : |(e z).1| = |(C z).1| := by
    by_cases h : 0 < (C x).1
    · simp only [e,ite_eq_left h]
    · simp only [e,ite_eq_right h,Homeomorph.trans_apply,Homeomorph.coe_prodCongr,
        Homeomorph.coe_neg,Prod.map_fst,abs_neg]
  have heX : 0 < (e x).1 := by
    by_cases h : 0 < (C x).1
    · simpa only [e,ite_eq_left h] using h
    · simp only [e,ite_eq_right h,Homeomorph.trans_apply,Homeomorph.coe_prodCongr,
        Homeomorph.coe_neg,Prod.map_fst,Left.neg_pos_iff]
      exact lt_of_le_of_ne (le_of_not_gt h) hx
  have heW : (e x).1 < w := by simpa only [← hAbs,abs_of_pos heX] using hxw
  have heZero (z : ℍ) : (e z).1 = 0 ↔ (C z).1 = 0 := by
    constructor
    · intro h
      have he := hAbs z
      rw [h,abs_zero] at he
      exact abs_eq_zero.mp he.symm
    · intro h
      have he := hAbs z
      rw [h,abs_zero] at he
      exact abs_eq_zero.mp he
  have hBelong : axisSet a ⊆ {z : ℍ | (e z).1 = 0} :=
    fun z hz => (heZero z).mpr ((hZero z).mpr hz)
  exact hBelong.trans (boundary_of_half_strip_component e (translatedAxis Γ a) x w heX heW (by
    intro z hz
    exact mem_iUnion.mpr ⟨1,z,(hZero z).mp ((heZero z).mp hz),by
      simp only [Subgroup.coe_one,one_smul]⟩) (by
    intro z hz hz0
    exact hOwn z (by simpa only [hAbs z] using hz) (fun h => hz0 ((heZero z).mpr h))))

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
