import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.GradientPair
import Papers.WP.Proof.Spectral.NormalWeakH1.FrameApprox
import Papers.WP.Proof.External.Classical.CompactNormalWeakH1Density

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry WP.V5.Spectral.NetLowCount
open WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (X : ProperPointedMeasured) [CompactSpace X] (G : ConformalRealization X)

omit [CompactSpace X] in
private theorem smooth_real_zero : IsSmoothRealFunction X G (0 : X → ℝ) :=
  ⟨continuous_const, fun _ => contDiffOn_const⟩

omit [CompactSpace X] in
private theorem smooth_real_add {f g : X → ℝ} (hf : IsSmoothRealFunction X G f)
    (hg : IsSmoothRealFunction X G g) : IsSmoothRealFunction X G (f + g) :=
  ⟨hf.1.add hg.1, fun i => (hf.2 i).add (hg.2 i)⟩

omit [CompactSpace X] in
private theorem smooth_real_smul {f : X → ℝ} (hf : IsSmoothRealFunction X G f) (a : ℝ) :
    IsSmoothRealFunction X G (a • f) :=
  ⟨hf.1.const_smul a, fun i => (hf.2 i).const_smul a⟩

/-- Smooth real functions in the literal given complex atlas. -/
def compactSmoothFunctions : Submodule ℝ (X → ℝ) where
  carrier := {f | IsSmoothRealFunction X G f}
  zero_mem' := smooth_real_zero X G
  add_mem' := smooth_real_add X G
  smul_mem' a _ hf := smooth_real_smul X G hf a

def normalStrongComponent (a : Fin 2) (f : X → ℝ) : X → ℝ :=
  weakComponent X G (if a = 0 then strongChartX X G f else strongChartY X G f)

omit [CompactSpace X] in
private theorem normalStrongComponent_eq (a : Fin 2) (f : X → ℝ) (p : X) :
    letI := G.charts
    let i := chartIndex G.atlas p
    let z := (G.atlas.chart i) p
    normalStrongComponent X G a f p =
      realChartDerivative X G f i z (if a = 0 then 1 else Complex.I) /
        Real.sqrt (pointWeight G.weight p) := by
  let _ := G.charts
  intro i z
  by_cases h : a = 0 <;>
    simp only [normalStrongComponent, weakComponent, strongChartX, strongChartY, planePoint,
      Complex.eta, i, z, h, ite_true, ite_false]

theorem normalStrongComponent_memLp {f : X → ℝ} (hf : IsSmoothRealFunction X G f)
    (a : Fin 2) : MemLp (normalStrongComponent X G a f) 2 X.measure := by
  have hm := measurable_strong_normal_components X G hf
  have hEnergy := normal_gradientPair_continuous X G hf hf
  have hInt : Integrable (gradientPairDensity X G f f) X.measure :=
    hEnergy.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have haM : AEStronglyMeasurable (normalStrongComponent X G a f) X.measure := by
    by_cases h : a = 0
    · simpa only [normalStrongComponent, h, ite_true] using hm.1.aestronglyMeasurable
    · simpa only [normalStrongComponent, h, ite_false] using hm.2.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm haM).2
  refine hInt.mono' (haM.norm.pow 2) (ae_of_all _ (fun p => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs, strong_energy_density X G f]
  by_cases h : a = 0
  · simpa only [normalStrongComponent, h, ite_true] using
      le_add_of_nonneg_right (sq_nonneg (weakComponent X G (strongChartY X G f) p))
  · simpa only [normalStrongComponent, h, ite_false] using
      le_add_of_nonneg_left (sq_nonneg (weakComponent X G (strongChartX X G f) p))

private theorem normalStrongComponent_add (a : Fin 2)
    {f g : X → ℝ} (hf : IsSmoothRealFunction X G f) (hg : IsSmoothRealFunction X G g) :
    normalStrongComponent X G a (f + g) = normalStrongComponent X G a f + normalStrongComponent X G a g := by
  let _ := G.charts
  funext p
  let i := chartIndex G.atlas p
  let e := G.atlas.chart i
  let z := e p
  have hz : z ∈ e.target := e.map_source (chartIndex_mem G.atlas p)
  have hD (u : X → ℝ) (hu : IsSmoothRealFunction X G u) : DifferentiableAt ℝ (fun x => u (e.symm x)) z :=
    ((hu.2 i z hz).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  simp only [normalStrongComponent_eq, realChartDerivative, Pi.add_apply]
  rw [fderiv_fun_add (hD f hf) (hD g hg), add_apply, add_div]

private theorem normalStrongComponent_smul (a : Fin 2) {f : X → ℝ}
    (hf : IsSmoothRealFunction X G f) (c : ℝ) :
    normalStrongComponent X G a (c • f) = c • normalStrongComponent X G a f := by
  let _ := G.charts
  funext p
  let i := chartIndex G.atlas p
  let e := G.atlas.chart i
  let z := e p
  have hz : z ∈ e.target := e.map_source (chartIndex_mem G.atlas p)
  have hD : DifferentiableAt ℝ (fun x => f (e.symm x)) z :=
    ((hf.2 i z hz).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  simp only [normalStrongComponent_eq, realChartDerivative, Pi.smul_apply]
  let d := if a = 0 then (1 : ℂ) else Complex.I
  change fderiv ℝ (c • fun x : ℂ ↦ f (e.symm x)) z d / Real.sqrt (pointWeight G.weight p) =
    c • (fderiv ℝ (fun x : ℂ ↦ f (e.symm x)) z d / Real.sqrt (pointWeight G.weight p))
  rw [fderiv_const_smul hD, smul_apply, smul_eq_mul, mul_div_assoc, smul_eq_mul]

theorem compact_smooth_memLp {f : X → ℝ} (hf : IsSmoothRealFunction X G f) :
    MemLp f 2 X.measure := hf.1.memLp_of_hasCompactSupport (isClosed_tsupport f).isCompact

abbrev CompactFormAmbient := PiLp 2 (fun _ : Fin 3 => SurfaceL2 X)

/-- Encode the exact given mass and two computed normalized gradient components
in their common real L² graph. -/
def compactSmoothFormEmbedding : compactSmoothFunctions X G →ₗ[ℝ] CompactFormAmbient X where
  toFun u := WithLp.toLp 2 ![
    (compact_smooth_memLp X G u.property).toLp u.val,
    (normalStrongComponent_memLp X G u.property 0).toLp (normalStrongComponent X G 0 u.val),
    (normalStrongComponent_memLp X G u.property 1).toLp (normalStrongComponent X G 1 u.val)]
  map_add' u v := by
    apply PiLp.ext
    intro i
    have mass := MemLp.toLp_add (compact_smooth_memLp X G u.property) (compact_smooth_memLp X G v.property)
    have comp (a : Fin 2) :=
      MemLp.toLp_add (normalStrongComponent_memLp X G u.property a)
        (normalStrongComponent_memLp X G v.property a)
    fin_cases i
    · exact mass
    · change (normalStrongComponent_memLp X G (u + v).property 0).toLp
          (normalStrongComponent X G 0 (u.val + v.val)) =
        (normalStrongComponent_memLp X G u.property 0).toLp (normalStrongComponent X G 0 u.val) +
          (normalStrongComponent_memLp X G v.property 0).toLp (normalStrongComponent X G 0 v.val)
      simpa only [normalStrongComponent_add X G 0 u.property v.property] using comp 0
    · change (normalStrongComponent_memLp X G (u + v).property 1).toLp
          (normalStrongComponent X G 1 (u.val + v.val)) =
        (normalStrongComponent_memLp X G u.property 1).toLp (normalStrongComponent X G 1 u.val) +
          (normalStrongComponent_memLp X G v.property 1).toLp (normalStrongComponent X G 1 v.val)
      simpa only [normalStrongComponent_add X G 1 u.property v.property] using comp 1
  map_smul' c u := by
    apply PiLp.ext
    intro i
    have mass := MemLp.toLp_const_smul c (compact_smooth_memLp X G u.property)
    have comp (a : Fin 2) := MemLp.toLp_const_smul c (normalStrongComponent_memLp X G u.property a)
    fin_cases i
    · exact mass
    · change (normalStrongComponent_memLp X G (c • u).property 0).toLp
          (normalStrongComponent X G 0 (c • u.val)) =
        c • (normalStrongComponent_memLp X G u.property 0).toLp (normalStrongComponent X G 0 u.val)
      simpa only [normalStrongComponent_smul X G 0 u.property c] using comp 0
    · change (normalStrongComponent_memLp X G (c • u).property 1).toLp
          (normalStrongComponent X G 1 (c • u.val)) =
        c • (normalStrongComponent_memLp X G u.property 1).toLp (normalStrongComponent X G 1 u.val)
      simpa only [normalStrongComponent_smul X G 1 u.property c] using comp 1

/-- Hilbert completion of the smooth graph for the fixed original metric and area. -/
def compactNormalFormSpace : Submodule ℝ (CompactFormAmbient X) :=
  (compactSmoothFormEmbedding X G).range.topologicalClosure

instance : CompleteSpace (compactNormalFormSpace X G) :=
  isClosed_closure.completeSpace_coe

/-- Include a smooth function as its exact computed form vector. -/
def compactSmoothForm (f : compactSmoothFunctions X G) : compactNormalFormSpace X G :=
  ⟨compactSmoothFormEmbedding X G f, Submodule.le_topologicalClosure _ ⟨f, rfl⟩⟩

/-- The mass of a completed form element is its original first L² coordinate. -/
def compactNormalMass : compactNormalFormSpace X G →L[ℝ] SurfaceL2 X :=
  (PiLp.proj 2 (fun _ : Fin 3 => SurfaceL2 X) 0).comp (compactNormalFormSpace X G).subtypeL

def compactNormalGradient (u : compactNormalFormSpace X G) : GradientL2 X :=
  gradientLpPair X (u.val 1) (u.val 2)

theorem compactNormalForm_inner (u v : compactNormalFormSpace X G) :
    ⟪u, v⟫_ℝ = ⟪compactNormalMass X G u, compactNormalMass X G v⟫_ℝ +
      ⟪compactNormalGradient X G u, compactNormalGradient X G v⟫_ℝ := by
  change ⟪u.val, v.val⟫_ℝ = ⟪u.val 0, v.val 0⟫_ℝ +
    ⟪gradientLpPair X (u.val 1) (u.val 2), gradientLpPair X (v.val 1) (v.val 2)⟫_ℝ
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two, gradientLpPair,
    Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc]

theorem compactNormalMass_norm_le : ‖compactNormalMass X G‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  exact PiLp.norm_apply_le _ _

omit [CompactSpace X] in
private theorem normalized_pair_density (f g : X → ℝ) (p : X) :
    gradientPairDensity X G f g p =
      weakComponent X G (strongChartX X G f) p * weakComponent X G (strongChartX X G g) p +
        weakComponent X G (strongChartY X G f) p * weakComponent X G (strongChartY X G g) p := by
  let _ := G.charts
  have hWeight (a b : ℝ) : (a / Real.sqrt (pointWeight G.weight p)) *
      (b / Real.sqrt (pointWeight G.weight p)) = (a * b) / pointWeight G.weight p := by
    rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (pointWeight_pos G.weight p).le]
  simp only [gradientPairDensity, weakComponent, strongChartX, strongChartY, planePoint,
    Complex.eta, hWeight, add_div]

omit [CompactSpace X] in
theorem inner_toLp_real {f g : X → ℝ} (hf : MemLp f 2 X.measure) (hg : MemLp g 2 X.measure) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ p, f p * g p ∂X.measure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p hp hq
  simp [hp, hq, RCLike.inner_apply, mul_comm]

theorem smooth_gradient_inner_eq (f g : compactSmoothFunctions X G) :
    ⟪compactNormalGradient X G (compactSmoothForm X G f),
        compactNormalGradient X G (compactSmoothForm X G g)⟫_ℝ =
      ∫ p, gradientPairDensity X G f.val g.val p ∂X.measure := by
  change ⟪gradientLpPair X _ _, gradientLpPair X _ _⟫_ℝ = _
  simp only [gradientLpPair, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change ⟪(normalStrongComponent_memLp X G f.property 0).toLp _,
      (normalStrongComponent_memLp X G g.property 0).toLp _⟫_ℝ +
      ⟪(normalStrongComponent_memLp X G f.property 1).toLp _,
        (normalStrongComponent_memLp X G g.property 1).toLp _⟫_ℝ =
      ∫ p, gradientPairDensity X G f.val g.val p ∂X.measure
  rw [inner_toLp_real, inner_toLp_real, ← integral_add]
  · apply integral_congr_ae
    exact ae_of_all _ (fun p => (normalized_pair_density X G f.val g.val p).symm)
  · exact (normalStrongComponent_memLp X G f.property 0).integrable_mul
      (normalStrongComponent_memLp X G g.property 0)
  · exact (normalStrongComponent_memLp X G f.property 1).integrable_mul
      (normalStrongComponent_memLp X G g.property 1)

/-- The exact Hilbert form norm is the sum of the surface mass and the
computed conformal energy on smooth vectors. -/
theorem compactSmoothForm_norm_sq (f : compactSmoothFunctions X G) :
    ‖compactSmoothForm X G f‖ ^ 2 =
      (∫ p, (f.val p) ^ 2 ∂X.measure) + (∫ p, gradientPairDensity X G f.val f.val p ∂X.measure) := by
  rw [← real_inner_self_eq_norm_sq, compactNormalForm_inner, smooth_gradient_inner_eq,
    real_inner_self_eq_norm_sq]
  exact congrArg (fun v => v + ∫ p, gradientPairDensity X G f.val f.val p ∂X.measure)
    (realL2_norm_sq_eq_integral (compact_smooth_memLp X G f.property))

def compactWeakFormVector (f : X → ℝ) (dx dy : ℕ → Plane → ℝ)
    (h : HasWeakH1Gradient X G f dx dy) : CompactFormAmbient X :=
  WithLp.toLp 2 ![h.1.toLp f, h.2.1.toLp (weakComponent X G dx), h.2.2.1.toLp (weakComponent X G dy)]

omit G in
/-- Original weak functions enter the actual smooth form completion with
their existing mass and gradient representatives. -/
theorem compactWeakFormVector_mem [ConnectedSpace X] (W : SmoothRealization X)
    (f : X → ℝ) (dx dy : ℕ → Plane → ℝ) (h : HasWeakH1Gradient X W.toConformalRealization f dx dy) :
    compactWeakFormVector X W.toConformalRealization f dx dy h ∈
      compactNormalFormSpace X W.toConformalRealization := by
  let A := W.toConformalRealization
  obtain ⟨φ, hSmooth, hφ, hx, hy, hMass, hDX, hDY⟩ :=
    WP.Geometry.Classical.compact_normal_weak_h1_density X W f dx dy h
  let H (n : ℕ) : Fin 3 → SurfaceL2 X := ![(hφ n).toLp (φ n),
    (hx n).toLp (weakComponent X A (strongChartX X A (φ n))),
    (hy n).toLp (weakComponent X A (strongChartY X A (φ n)))]
  let h₀ : Fin 3 → SurfaceL2 X :=
    ![h.1.toLp f, h.2.1.toLp (weakComponent X A dx), h.2.2.1.toLp (weakComponent X A dy)]
  have hT : Tendsto H atTop (𝓝 h₀) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact hMass
    · exact hDX
    · exact hDY
  have hForm : Tendsto (fun n => WithLp.toLp 2 (H n)) atTop (𝓝 (WithLp.toLp 2 h₀)) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => SurfaceL2 X)).tendsto h₀).comp hT
  have hIn (n : ℕ) : WithLp.toLp 2 (H n) ∈ (compactSmoothFormEmbedding X A).range := by
    refine ⟨⟨φ n, hSmooth n⟩, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  exact mem_closure_of_tendsto hForm (Eventually.of_forall hIn)

omit G in
def compactWeakForm [ConnectedSpace X] (W : SmoothRealization X)
    (f : X → ℝ) (dx dy : ℕ → Plane → ℝ) (h : HasWeakH1Gradient X W.toConformalRealization f dx dy) :
    compactNormalFormSpace X W.toConformalRealization :=
  ⟨compactWeakFormVector X W.toConformalRealization f dx dy h,
    compactWeakFormVector_mem X W f dx dy h⟩

omit G in
theorem compactWeakForm_mass [ConnectedSpace X] (W : SmoothRealization X)
    (f : X → ℝ) (dx dy : ℕ → Plane → ℝ) (h : HasWeakH1Gradient X W.toConformalRealization f dx dy) :
    compactNormalMass X W.toConformalRealization (compactWeakForm X W f dx dy h) = h.1.toLp f := rfl

omit G in
theorem compactWeakForm_energy [ConnectedSpace X] (W : SmoothRealization X)
    (f : X → ℝ) (dx dy : ℕ → Plane → ℝ) (h : HasWeakH1Gradient X W.toConformalRealization f dx dy) :
    ‖compactNormalGradient X W.toConformalRealization (compactWeakForm X W f dx dy h)‖ ^ 2 =
      weakEnergy X W.toConformalRealization dx dy := by
  let A := W.toConformalRealization
  change ‖gradientLpPair X (h.2.1.toLp (weakComponent X A dx))
    (h.2.2.1.toLp (weakComponent X A dy))‖ ^ 2 = weakEnergy X A dx dy
  rw [gradientLpPair_norm_sq, realL2_norm_sq_eq_integral, realL2_norm_sq_eq_integral, weakEnergy,
    integral_add h.2.1.integrable_sq h.2.2.1.integrable_sq]

end WP.V5.Spectral.NormalWeakH1
