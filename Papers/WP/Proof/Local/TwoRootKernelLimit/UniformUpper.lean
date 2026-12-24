import Papers.WP.Proof.Local.TwoRootKernelLimit.Physical

/-! Only the upper second-moment route is needed. Uniform numeric kernel
convergence gives a genuine NN length-integral upper limit without claiming
a pointwise source factorization or adding continuity of the root I_f. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped Classical ENNReal BigOperators Topology
namespace WP.V5.Stage1.PairKernelLimit
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex

/-- Exact error control on the ORIGINAL positive physical edge measure,
with ONE twist Jacobian. Only a bounded NN weight is used; no measurability
or integrability premise for the limiting numeric model is required. -/
theorem weighted_physical_box_uniform_upper (r : ℕ) (W C eps : ℝ)
    (hW : 0≤W) (hC : 0≤C) (w : PositiveLengths r→ℝ≥0∞)
    (K L : PositiveLengths r→ℝ)
    (hw : ∀x∈physicalBox r W,w x≤ENNReal.ofReal C)
    (he : ∀x∈physicalBox r W,|K x-L x|≤eps) :
    (∫⁻x : PositiveLengths r,w x*ENNReal.ofReal (K x)*∏i,ENNReal.ofReal (x.val i)
      ∂positiveLengthMeasure.restrict (physicalBox r W))≤
      (∫⁻x : PositiveLengths r,w x*ENNReal.ofReal (L x)*∏i,ENNReal.ofReal (x.val i)
        ∂positiveLengthMeasure.restrict (physicalBox r W))+
      ENNReal.ofReal (C*W^r*eps)*(positiveLengthMeasure.restrict (physicalBox r W)) univ:=by
  have hbox : MeasurableSet (physicalBox r W):=by
    have hm : MeasurableSet (⋂i : Fin r,{x : PositiveLengths r|x.val i≤W}):=
      MeasurableSet.iInter (fun i=>measurableSet_le
        ((measurable_pi_apply i).comp measurable_subtype_coe) measurable_const)
    convert hm using 1
    ext x
    simp only [physicalBox,Set.mem_ofPred_eq,Set.mem_iInter]
  have hp (x : PositiveLengths r) (hx : x∈physicalBox r W) :
      w x*ENNReal.ofReal (K x)*∏i,ENNReal.ofReal (x.val i)≤
        w x*ENNReal.ofReal (L x)*∏i,ENNReal.ofReal (x.val i)+ENNReal.ofReal (C*W^r*eps):=by
    have hK : K x≤L x+eps:=by
      have hh:=(le_abs_self (K x-L x)).trans (he x hx)
      linarith
    have hNN : ENNReal.ofReal (K x)≤ENNReal.ofReal (L x)+ENNReal.ofReal eps:=
      (ENNReal.ofReal_le_ofReal hK).trans ENNReal.ofReal_add_le
    have hJ : (∏i : Fin r,ENNReal.ofReal (x.val i))≤ENNReal.ofReal (W^r):=by
      calc
        _≤∏_i : Fin r,ENNReal.ofReal W:=
          Finset.prod_le_prod (fun i _=>ENNReal.ofReal_le_ofReal (hx i))
        _=ENNReal.ofReal (∏_i : Fin r,W):=
          (ENNReal.ofReal_prod_of_nonneg (fun _ _=>hW)).symm
        _=_:=by simp
    calc
      _≤w x*(ENNReal.ofReal (L x)+ENNReal.ofReal eps)*∏i,ENNReal.ofReal (x.val i):=
        mul_le_mul' (mul_le_mul' le_rfl hNN) le_rfl
      _=w x*ENNReal.ofReal (L x)*∏i,ENNReal.ofReal (x.val i)+
          w x*ENNReal.ofReal eps*∏i,ENNReal.ofReal (x.val i):=by rw [mul_add,add_mul]
      _≤w x*ENNReal.ofReal (L x)*∏i,ENNReal.ofReal (x.val i)+
          ENNReal.ofReal C*ENNReal.ofReal eps*ENNReal.ofReal (W^r):=
        add_le_add le_rfl (mul_le_mul' (mul_le_mul' (hw x hx) le_rfl) hJ)
      _=_:=by
        rw [ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hW _)),ENNReal.ofReal_mul hC]
        ac_rfl
  calc
    _≤∫⁻x : PositiveLengths r,
        (w x*ENNReal.ofReal (L x)*∏i,ENNReal.ofReal (x.val i))+ENNReal.ofReal (C*W^r*eps)
          ∂positiveLengthMeasure.restrict (physicalBox r W):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hbox] with x hx
      exact hp x hx
    _=_:=by rw [lintegral_add_right _ measurable_const,lintegral_const]

/-- Uniform convergence of an actual numeric kernel on the physical box
transfers to the required eventual NN integral upper bound. Finiteness of
the ORIGINAL edge measure is derived from its actual subtype embedding. -/
theorem eventual_weighted_box_upper_of_uniform (r : ℕ) (W C : ℝ)
    (hW : 0≤W) (hC : 0≤C) (w : PositiveLengths r→ℝ≥0∞)
    (K : ℕ→PositiveLengths r→ℝ) (L : PositiveLengths r→ℝ)
    (hw : ∀x∈physicalBox r W,w x≤ENNReal.ofReal C)
    (hLim : TendstoUniformlyOn K L atTop (physicalBox r W)) :
    ∀eps : ℝ,0<eps→∀ᶠm in atTop,
      (∫⁻x : PositiveLengths r,w x*ENNReal.ofReal (K m x)*∏i,ENNReal.ofReal (x.val i)
        ∂positiveLengthMeasure.restrict (physicalBox r W))≤
        (∫⁻x : PositiveLengths r,w x*ENNReal.ofReal (L x)*∏i,ENNReal.ofReal (x.val i)
          ∂positiveLengthMeasure.restrict (physicalBox r W))+ENNReal.ofReal eps:=by
  let mu:=positiveLengthMeasure.restrict (physicalBox r W)
  have hfin : IsFiniteMeasure mu:=by
    have he : MeasurableEmbedding (Subtype.val : PositiveLengths r→(Fin r→ℝ)):=
      MeasurableEmbedding.subtype_coe (measurableSet_positive_lengths r)
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ,positiveLengthMeasure,he.comap_apply]
    have hs : Subtype.val '' physicalBox r W⊆Icc (fun _ : Fin r=>(0 : ℝ)) (fun _=>W):=by
      rintro x ⟨y,hy,rfl⟩
      exact ⟨fun i=>(y.property i).le,hy⟩
    exact lt_of_le_of_lt (measure_mono hs) isCompact_Icc.measure_lt_top
  let _ : IsFiniteMeasure mu:=hfin
  let D:=C*W^r*mu.real univ
  have hD : 0≤D:=by dsimp only [D];positivity
  intro eps heps
  let delta:=eps/(D+1)
  have hd : 0<delta:=div_pos heps (by linarith)
  have hev : ∀ᶠm in atTop,∀x∈physicalBox r W,|K m x-L x|≤delta:=by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hLim) delta hd] with m hm
    intro x hx
    simpa only [Real.dist_eq,abs_sub_comm] using (hm x hx).le
  filter_upwards [hev] with m hm
  have hupper:=weighted_physical_box_uniform_upper r W C delta hW hC w (K m) L hw hm
  have hmu : ENNReal.ofReal (mu.real univ)=mu univ:=
    ENNReal.ofReal_toReal (measure_ne_top mu univ)
  calc
    _≤(∫⁻x : PositiveLengths r,w x*ENNReal.ofReal (L x)*∏i,ENNReal.ofReal (x.val i) ∂mu)+
        ENNReal.ofReal (C*W^r*delta)*mu univ:=hupper
    _=(∫⁻x : PositiveLengths r,w x*ENNReal.ofReal (L x)*∏i,ENNReal.ofReal (x.val i) ∂mu)+
        ENNReal.ofReal (D*delta):=by
      rw [←hmu,←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC (pow_nonneg hW _)) hd.le)]
      congr 2
      dsimp only [D]
      ring
    _≤_:=by
      apply add_le_add le_rfl
      apply ENNReal.ofReal_le_ofReal
      dsimp only [delta]
      rw [←mul_div_assoc]
      exact (div_le_iff₀ (by linarith : 0<D+1)).mpr (by nlinarith)

end WP.V5.Stage1.PairKernelLimit
