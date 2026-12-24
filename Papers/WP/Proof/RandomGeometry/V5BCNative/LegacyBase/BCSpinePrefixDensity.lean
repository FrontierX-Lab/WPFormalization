import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCCriticalFunctions

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.BC

/-- Literal product of the BC oriented split density and the ordinary finite-child
Boltzmann density, for all actually retained branch angles and sibling shapes. -/
def localSpineProduct : ℝ → (c : PrefixContext Unit) → Coordinates (c.plug .nil) → ℝ
  | _, .hole, _ => 1
  | θ, .left () s c, p =>
    let q := splitBranch (c.plug .nil) s p
    (criticalF q.1.2 * criticalH q.1.1 / criticalH θ) *
      (criticalXi ^ s.numLeaves / criticalF q.1.2) *
      localSpineProduct q.1.1 c q.2.1
  | θ, .right () s c, p =>
    let q := splitBranch s (c.plug .nil) p
    (criticalF q.1.1 * criticalH q.1.2 / criticalH θ) *
      (criticalXi ^ s.numLeaves / criticalF q.1.1) *
      localSpineProduct q.1.2 c q.2.2

/-- The cancellation and telescope are proved on the same actual prefix cell.
There is no supplied prefix likelihood or terminal-type identification. -/
theorem localSpineProduct_telescope (θ : ℝ) (c : PrefixContext Unit)
    (p : Coordinates (c.plug .nil)) (hp : Admissible θ (c.plug .nil) p) :
    localSpineProduct θ c p =
      criticalXi ^ c.sideLeaves * criticalH (terminalType θ c p) / criticalH θ := by
  induction c generalizing θ with
  | hole =>
    simp only [localSpineProduct, PrefixContext.sideLeaves, pow_zero, one_mul, terminalType,
      div_self (criticalH_pos θ hp).ne']
  | left a s c hc =>
    cases a
    change Coordinates (.node () (c.plug .nil) s) at p
    change Admissible θ (.node () (c.plug .nil) s) p at hp
    let q := splitBranch (c.plug .nil) s p
    have hdom := (admissible_branch_iff θ (c.plug .nil) s p).mp hp
    change 0 ≤ θ ∧ θ < Real.pi ∧ θ < q.1.1 + q.1.2 ∧ q.1.1 + q.1.2 < Real.pi ∧
      Admissible q.1.1 (c.plug .nil) q.2.1 ∧ Admissible q.1.2 s q.2.2 at hdom
    have hspine := hdom.2.2.2.2.1
    have hsib := admissible_type_bounds _ _ _ hdom.2.2.2.2.2
    have hparentH := criticalH_pos θ ⟨hdom.1, hdom.2.1⟩
    have hspineH := criticalH_pos _ (admissible_type_bounds _ _ _ hspine)
    have hsibF := criticalF_pos q.1.2 ⟨hsib.1, hsib.2.le⟩
    change (criticalF q.1.2 * criticalH q.1.1 / criticalH θ) *
      (criticalXi ^ s.numLeaves / criticalF q.1.2) * localSpineProduct q.1.1 c q.2.1 =
      criticalXi ^ (s.numLeaves + c.sideLeaves) *
        criticalH (terminalType q.1.1 c q.2.1) / criticalH θ
    rw [hc _ _ hspine, pow_add]
    field_simp [hparentH.ne', hspineH.ne', hsibF.ne']
  | right a s c hc =>
    cases a
    change Coordinates (.node () s (c.plug .nil)) at p
    change Admissible θ (.node () s (c.plug .nil)) p at hp
    let q := splitBranch s (c.plug .nil) p
    have hdom := (admissible_branch_iff θ s (c.plug .nil) p).mp hp
    change 0 ≤ θ ∧ θ < Real.pi ∧ θ < q.1.1 + q.1.2 ∧ q.1.1 + q.1.2 < Real.pi ∧
      Admissible q.1.1 s q.2.1 ∧ Admissible q.1.2 (c.plug .nil) q.2.2 at hdom
    have hspine := hdom.2.2.2.2.2
    have hsib := admissible_type_bounds _ _ _ hdom.2.2.2.2.1
    have hparentH := criticalH_pos θ ⟨hdom.1, hdom.2.1⟩
    have hspineH := criticalH_pos _ (admissible_type_bounds _ _ _ hspine)
    have hsibF := criticalF_pos q.1.1 ⟨hsib.1, hsib.2.le⟩
    change (criticalF q.1.1 * criticalH q.1.2 / criticalH θ) *
      (criticalXi ^ s.numLeaves / criticalF q.1.1) * localSpineProduct q.1.2 c q.2.2 =
      criticalXi ^ (s.numLeaves + c.sideLeaves) *
        criticalH (terminalType q.1.2 c q.2.2) / criticalH θ
    rw [hc _ _ hspine, pow_add]
    field_simp [hparentH.ne', hspineH.ne', hsibF.ne']

@[fun_prop]
theorem measurable_localSpineProduct_joint (c : PrefixContext Unit) :
    Measurable (fun p : ℝ × Coordinates (c.plug .nil) ↦ localSpineProduct p.1 c p.2) := by
  have hF := continuous_criticalF.measurable
  have hH := continuous_criticalH.measurable
  induction c with
  | hole => exact measurable_const
  | left a s c hc =>
    cases a
    have hq : Measurable (fun p : ℝ × Coordinates (.node () (c.plug .nil) s) ↦
        splitBranch (c.plug .nil) s p.2) :=
      (splitBranch (c.plug .nil) s).measurable.comp measurable_snd
    have hr := hc.comp (hq.fst.fst.prodMk hq.snd.fst)
    exact ((((hF.comp hq.fst.snd).mul (hH.comp hq.fst.fst)).div
      (hH.comp measurable_fst)).mul
      (measurable_const.div (hF.comp hq.fst.snd))).mul hr
  | right a s c hc =>
    cases a
    have hq : Measurable (fun p : ℝ × Coordinates (.node () s (c.plug .nil)) ↦
        splitBranch s (c.plug .nil) p.2) :=
      (splitBranch s (c.plug .nil)).measurable.comp measurable_snd
    have hr := hc.comp (hq.fst.snd.prodMk hq.snd.snd)
    exact ((((hF.comp hq.fst.fst).mul (hH.comp hq.fst.snd)).div
      (hH.comp measurable_fst)).mul
      (measurable_const.div (hF.comp hq.fst.fst))).mul hr

@[fun_prop]
theorem measurable_localSpineProduct (θ : ℝ) (c : PrefixContext Unit) :
    Measurable (localSpineProduct θ c) :=
  (measurable_localSpineProduct_joint c).comp (measurable_const.prodMk measurable_id)

open Classical in
def infinitePrefixDensity (θ : ℝ) (c : PrefixContext Unit)
    (p : Coordinates (c.plug .nil)) : ℝ≥0∞ :=
  if Admissible θ (c.plug .nil) p then ENNReal.ofReal (localSpineProduct θ c p) else 0

@[fun_prop]
theorem measurable_infinitePrefixDensity (θ : ℝ) (c : PrefixContext Unit) :
    Measurable (infinitePrefixDensity θ c) := by
  classical
  exact Measurable.ite (measurableSet_admissible θ (c.plug .nil))
    (measurable_localSpineProduct θ c).ennreal_ofReal measurable_const

def infinitePrefixComponent (θ : ℝ) (c : PrefixContext Unit) :
    Measure (Coordinates (c.plug .nil)) :=
  (angleVolume (c.plug .nil)).withDensity (infinitePrefixDensity θ c)

open Classical in
theorem infinitePrefixDensity_telescope (θ : ℝ) (c : PrefixContext Unit)
    (p : Coordinates (c.plug .nil)) :
    infinitePrefixDensity θ c p = if Admissible θ (c.plug .nil) p then
      ENNReal.ofReal (criticalXi ^ c.sideLeaves * criticalH (terminalType θ c p) / criticalH θ)
    else 0 := by
  classical
  unfold infinitePrefixDensity
  split_ifs with hp
  · rw [localSpineProduct_telescope θ c p hp]
  · rfl

theorem terminalType_bounds (θ : ℝ) (c : PrefixContext Unit)
    (p : Coordinates (c.plug .nil)) (hp : Admissible θ (c.plug .nil) p) :
    terminalType θ c p ∈ Ico 0 Real.pi := by
  induction c generalizing θ with
  | hole => exact hp
  | left a s c hc =>
    cases a
    change Coordinates (.node () (c.plug .nil) s) at p
    change Admissible θ (.node () (c.plug .nil) s) p at hp
    have hdom := (admissible_branch_iff θ (c.plug .nil) s p).mp hp
    change 0 ≤ θ ∧ θ < Real.pi ∧ _ ∧ _ ∧
      Admissible _ (c.plug .nil) _ ∧ Admissible _ s _ at hdom
    exact hc _ _ hdom.2.2.2.2.1
  | right a s c hc =>
    cases a
    change Coordinates (.node () s (c.plug .nil)) at p
    change Admissible θ (.node () s (c.plug .nil)) p at hp
    have hdom := (admissible_branch_iff θ s (c.plug .nil) p).mp hp
    change 0 ≤ θ ∧ θ < Real.pi ∧ _ ∧ _ ∧
      Admissible _ s _ ∧ Admissible _ (c.plug .nil) _ at hdom
    exact hc _ _ hdom.2.2.2.2.2

/-- Cancellation only uses finite positive scale/H factors; the actual coefficients
may be zero or infinite. Thus no wanted coefficient-finiteness hypothesis is added. -/
theorem likelihood_mul_telescope (x h₀ hₜ A B q : ℝ≥0∞) (M K : ℕ)
    (hx0 : x ≠ 0) (hxt : x ≠ ∞) (h₀0 : h₀ ≠ 0) (h₀t : h₀ ≠ ∞)
    (hₜ0 : hₜ ≠ 0) (hₜt : hₜ ≠ ∞) :
    (x ^ M * hₜ / h₀) *
        (q * ((x ^ K * B / hₜ) / (x ^ (M + K) * A / h₀))) = A⁻¹ * (q * B) := by
  have hxN0 : x ^ (M + K) ≠ 0 := pow_ne_zero _ hx0
  have hxNt : x ^ (M + K) ≠ ∞ := ENNReal.pow_ne_top hxt
  have hden : (x ^ (M + K) * A / h₀)⁻¹ = (x ^ (M + K))⁻¹ * A⁻¹ * h₀ := by
    rw [ENNReal.inv_div (Or.inl h₀t) (Or.inl h₀0), div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hxN0) (Or.inl hxNt)]
    ac_rfl
  calc
    _ = (x ^ M * hₜ * h₀⁻¹) *
        (q * ((x ^ K * B * hₜ⁻¹) * ((x ^ (M + K))⁻¹ * A⁻¹ * h₀))) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hden]
    _ = (x ^ (M + K) * (x ^ (M + K))⁻¹) * (hₜ * hₜ⁻¹) * (h₀⁻¹ * h₀) *
        (A⁻¹ * (q * B)) := by
      rw [pow_add]
      ac_rfl
    _ = _ := by
      rw [ENNReal.mul_inv_cancel hxN0 hxNt, ENNReal.mul_inv_cancel hₜ0 hₜt,
        ENNReal.inv_mul_cancel h₀0 h₀t, one_mul, one_mul, one_mul]

open Classical in
/-- The paper's literal likelihood on the actual off-cemetery support. The extra
admissibility guard only specifies the value outside that support. -/
def prefixLikelihood (θ : ℝ) (N : ℕ) (c : PrefixContext Unit)
    (p : Coordinates (c.plug .nil)) : ℝ≥0∞ :=
  if Admissible θ (c.plug .nil) p ∧ c.sideLeaves < N then
    (((N - c.sideLeaves : ℕ) : ℝ≥0∞) / N) *
      (((ENNReal.ofReal criticalXi) ^ (N - c.sideLeaves) *
        treeCoefficient (N - c.sideLeaves) (terminalType θ c p) /
          ENNReal.ofReal (criticalH (terminalType θ c p))) /
       ((ENNReal.ofReal criticalXi) ^ N * treeCoefficient N θ /
          ENNReal.ofReal (criticalH θ)))
  else 0

@[fun_prop]
theorem measurable_prefixLikelihood (θ : ℝ) (N : ℕ) (c : PrefixContext Unit) :
    Measurable (prefixLikelihood θ N c) := by
  classical
  have hcoef := (measurable_treeCoefficient (N - c.sideLeaves)).comp
    (measurable_terminalType θ c)
  have hH := ((continuous_criticalH.measurable).comp
    (measurable_terminalType θ c)).ennreal_ofReal
  exact Measurable.ite
    ((measurableSet_admissible θ (c.plug .nil)).inter (MeasurableSet.const _))
    (measurable_const.mul (((measurable_const.mul hcoef).div hH).div measurable_const))
    measurable_const

/-- Pointwise density identity. No finiteness or nonvanishing of the actual a_N
coefficients is assumed; only the proved finite positive Bessel scale/H factors cancel. -/
theorem infinite_density_mul_likelihood (θ : ℝ) (N : ℕ) (c : PrefixContext Unit)
    (p : Coordinates (c.plug .nil)) :
    infinitePrefixDensity θ c p * prefixLikelihood θ N c p =
      (treeCoefficient N θ)⁻¹ * finitePrefixDensity θ N c p := by
  classical
  by_cases hp : Admissible θ (c.plug .nil) p
  · by_cases hMN : c.sideLeaves < N
    · have hHθ := criticalH_pos θ (admissible_type_bounds θ (c.plug .nil) p hp)
      have hHt := criticalH_pos _ (terminalType_bounds θ c p hp)
      rw [infinitePrefixDensity_telescope, ite_eq_left hp, prefixLikelihood,
        ite_eq_left ⟨hp, hMN⟩, finitePrefixDensity, ite_eq_left hp,
        ENNReal.ofReal_div_of_pos hHθ, ENNReal.ofReal_mul (pow_nonneg criticalXi_pos.le _),
        ENNReal.ofReal_pow criticalXi_pos.le]
      have hpow : (ENNReal.ofReal criticalXi) ^ N =
          (ENNReal.ofReal criticalXi) ^ (c.sideLeaves + (N - c.sideLeaves)) := by
        congr 1
        omega
      rw [hpow]
      exact likelihood_mul_telescope _ _ _ _ _ _ _ _
        (ENNReal.ofReal_pos.mpr criticalXi_pos).ne' ENNReal.ofReal_ne_top
        (ENNReal.ofReal_pos.mpr hHθ).ne' ENNReal.ofReal_ne_top
        (ENNReal.ofReal_pos.mpr hHt).ne' ENNReal.ofReal_ne_top
    · have hg : ¬ (Admissible θ (c.plug .nil) p ∧ c.sideLeaves < N) :=
        fun h ↦ hMN h.2
      rw [prefixLikelihood, ite_eq_right hg, mul_zero]
      simp only [finitePrefixDensity, Nat.sub_eq_zero_of_le (not_lt.mp hMN), Nat.cast_zero,
        ENNReal.zero_div, zero_mul, mul_zero]
  · simp only [infinitePrefixDensity, ite_eq_right hp, zero_mul,
      finitePrefixDensity, mul_zero]

/-- The new marked-prefix RN equality on every actual continuous-angle context
component. Both measures were independently built from actual cell pushforwards
and local BC split/finite-child products, respectively. -/
theorem finite_infinite_prefix_RN (θ : ℝ) (N : ℕ) (c : PrefixContext Unit) :
    finitePrefixComponent θ N c =
      (infinitePrefixComponent θ c).withDensity (prefixLikelihood θ N c) := by
  rw [finitePrefixComponent_eq_density, infinitePrefixComponent,
    ← withDensity_mul _ (measurable_infinitePrefixDensity θ c)
      (measurable_prefixLikelihood θ N c)]
  apply congrArg (fun f : Coordinates (c.plug .nil) → ℝ≥0∞ ↦
    (angleVolume (c.plug .nil)).withDensity f)
  funext p
  exact (infinite_density_mul_likelihood θ N c p).symm

/-- The probability of the literal prefix event in the same decoded whole tree. -/
def algorithmMarkMass (c : PrefixContext Unit) (t : Shape) (x : Coordinates (c.plug t)) :
    ℝ≥0∞ :=
  let z := splitContext c t x
  let C := decodeContext c z.1
  let T := decode t z.2
  (uniformTip (C.plug T)).toMeasure
    {i | ∃ j : Fin T.numLeaves, markedPrefix c.depth (C.plug T) i = some (C, ⟨T, j⟩)}

theorem algorithmMarkMass_eq (c : PrefixContext Unit) (t : Shape)
    (x : Coordinates (c.plug t)) :
    algorithmMarkMass c t x = (t.numLeaves : ℝ≥0∞) / (c.plug t).numLeaves :=
  (actual_cell_mark_factor c t x).2

/-- The finite component really integrates the implemented mark/prefix event;
its constant factor is derived from the event and not postulated as its law. -/
theorem finitePrefixTerm_apply_algorithm (θ : ℝ) (N : ℕ) (c : PrefixContext Unit)
    (t : Shape) (S : Set (Coordinates (c.plug .nil))) (hS : MeasurableSet S) :
    finitePrefixTerm θ N c t S =
      ∫⁻ x, if (c.plug t).numLeaves = N then
        ((fun y ↦ (splitContext c t y).1) ⁻¹' S).indicator (algorithmMarkMass c t) x
      else 0 ∂cellMeasure θ (c.plug t) := by
  classical
  have hmap : Measurable (fun y ↦ (splitContext c t y).1) :=
    measurable_fst.comp (splitContext c t).measurable
  by_cases hsize : (c.plug t).numLeaves = N
  · rw [finitePrefixTerm, ite_eq_left hsize, Measure.smul_apply, Measure.map_apply hmap hS]
    have hmass : algorithmMarkMass c t = fun _ ↦ (t.numLeaves : ℝ≥0∞) / N := by
      funext x
      rw [algorithmMarkMass_eq, hsize]
    simp_rw [ite_eq_left hsize]
    rw [hmass, lintegral_indicator (hmap hS), lintegral_const, Measure.restrict_apply_univ]
    exact smul_eq_mul _ _
  · simp [finitePrefixTerm, hsize]

theorem measurable_sigma_inclusion {I : Type*} {B : I → Type*}
    [m : ∀ i, MeasurableSpace (B i)] (i : I) : Measurable (Sigma.mk i : B i → Sigma B) :=
  Measurable.of_le_map (iInf_le _ i)

theorem measurable_sigma_sections {I A : Type*} {B : I → Type*}
    [m : ∀ i, MeasurableSpace (B i)] [MeasurableSpace A] (f : Sigma B → A)
    (hf : ∀ i, Measurable (f ∘ Sigma.mk i)) : Measurable f := by
  intro S hS
  change MeasurableSet[⨅ i, (m i).map (Sigma.mk i)] (f ⁻¹' S)
  apply MeasurableSpace.measurableSet_iInf.mpr
  exact fun i ↦ hf i hS

/-- Pulling a target density back through its actual measurable coding map. -/
theorem withDensity_map_pullback {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (f : A → B) (hf : Measurable f) (g : B → ℝ≥0∞) (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  classical
  ext S hS
  rw [withDensity_apply _ hS, Measure.map_apply hf hS, withDensity_apply _ (hf hS),
    ← lintegral_indicator hS, ← lintegral_indicator (hf hS),
    lintegral_map (hg.indicator hS) hf]
  apply lintegral_congr
  intro x
  by_cases hx : f x ∈ S
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ f ⁻¹' S from hx),
      Function.comp_apply]
  · simp only [Set.indicator_of_notMem hx,
      Set.indicator_of_notMem (show x ∉ f ⁻¹' S from hx)]

abbrev PrefixIndex (h : ℕ) := {c : PrefixContext Unit // c.depth = h}

/-- All continuous marked-prefix components, with the stock coproduct measurable space. -/
abbrev PrefixSpace (h : ℕ) := Σ c : PrefixIndex h, Coordinates (c.val.plug .nil)

def finitePrefixOffCemetery (θ : ℝ) (N h : ℕ) : Measure (PrefixSpace h) :=
  Measure.sum fun c : PrefixIndex h ↦
    (finitePrefixComponent θ N c.val).map (Sigma.mk c)

def infinitePrefixMeasure (θ : ℝ) (h : ℕ) : Measure (PrefixSpace h) :=
  Measure.sum fun c : PrefixIndex h ↦
    (infinitePrefixComponent θ c.val).map (Sigma.mk c)

def prefixLikelihoodOnSpace (θ : ℝ) (N h : ℕ) (p : PrefixSpace h) : ℝ≥0∞ :=
  prefixLikelihood θ N p.1.val p.2

@[fun_prop]
theorem measurable_prefixLikelihoodOnSpace (θ : ℝ) (N h : ℕ) :
    Measurable (prefixLikelihoodOnSpace θ N h) :=
  measurable_sigma_sections _ fun c ↦ measurable_prefixLikelihood θ N c.val

/-- The same literal likelihood on the whole actual h-prefix coproduct, not merely
on an independently chosen density model. Probability normalization and cemetery
mass identification are separate from this proved measured equality. -/
theorem finite_infinite_full_prefix_RN (θ : ℝ) (N h : ℕ) :
    finitePrefixOffCemetery θ N h =
      (infinitePrefixMeasure θ h).withDensity (prefixLikelihoodOnSpace θ N h) := by
  rw [finitePrefixOffCemetery, infinitePrefixMeasure, withDensity_sum]
  apply congrArg Measure.sum
  funext c
  rw [withDensity_map_pullback _ _ (measurable_sigma_inclusion c) _
    (measurable_prefixLikelihoodOnSpace θ N h)]
  exact congrArg (fun μ : Measure (Coordinates (c.val.plug .nil)) ↦
    μ.map (@Sigma.mk (PrefixIndex h)
      (fun d : PrefixIndex h ↦ Coordinates (d.val.plug .nil)) c))
    (finite_infinite_prefix_RN θ N c.val)

end WP.V5.BC
