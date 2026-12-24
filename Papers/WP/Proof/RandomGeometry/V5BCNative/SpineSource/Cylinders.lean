import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.FiniteCylinders

/-! Exact finite-cylinder equality and the complete source-existence tuple.
No previous source or cylinder law is a premise of the construction. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.SourceConstruction
open MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal
open Common Common.Followup
open WP.V5.Brownian.TerminalDictionary

def historyPrefix (n : ℕ) (p : Finset.Iic n → SpineStep) : PrefixData (n+1) :=
  fun i => p ⟨i.val,Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩

lemma measurable_historyPrefix (n : ℕ) : Measurable (historyPrefix n) :=
  measurable_pi_iff.mpr fun _i => measurable_pi_apply _

lemma measurable_takePrefix (n : ℕ) : Measurable (takePrefix n) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply i.val

lemma snoc_historyPrefix (n : ℕ) (ω : Trajectory) :
    Fin.snoc (historyPrefix n (frestrictLe n ω)) (ω (n+1)) = takePrefix (n+2) ω := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last,takePrefix,Fin.val_last]
  · simp only [Fin.snoc_castSucc,historyPrefix,takePrefix,frestrictLe_apply,Fin.val_castSucc]

lemma raw_integral_forward (n : ℕ) (θ : SpineType)
    (f : PrefixData (n+2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω,f (takePrefix (n+2) ω) ∂rawLaw θ) =
      ∫⁻ ω, ∫⁻ s,f (Fin.snoc (takePrefix (n+1) ω) s)
        ∂terminalStepKernel n (takePrefix (n+1) ω) ∂rawLaw θ := by
  let g : (Finset.Iic n → SpineStep) × SpineStep → ℝ≥0∞ :=
    fun q => f (Fin.snoc (historyPrefix n q.1) q.2)
  have hg : Measurable g :=
    hf.comp ((measurable_snoc (n+1)).comp
      (((measurable_historyPrefix n).comp measurable_fst).prodMk measurable_snd))
  have hp : Measurable (fun ω : Trajectory => (frestrictLe n ω,ω (n+1))) :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply (n+1))
  have he : (rawLaw θ).map (frestrictLe n) ⊗ₘ historyKernel n =
      (rawLaw θ).map (fun ω => (frestrictLe n ω,ω (n+1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  calc
    _ = ∫⁻ ω,g (frestrictLe n ω,ω (n+1)) ∂rawLaw θ := by
      apply lintegral_congr
      intro ω
      dsimp only [g]
      rw [snoc_historyPrefix]
    _ = ∫⁻ q,g q ∂((rawLaw θ).map (fun ω => (frestrictLe n ω,ω (n+1)))) :=
      (lintegral_map hg hp).symm
    _ = ∫⁻ q,g q ∂((rawLaw θ).map (frestrictLe n) ⊗ₘ historyKernel n) := by rw [he]
    _ = ∫⁻ a, ∫⁻ s,g (a,s) ∂historyKernel n a ∂((rawLaw θ).map (frestrictLe n)) :=
      Measure.lintegral_compProd hg
    _ = ∫⁻ ω, ∫⁻ s,g (frestrictLe n ω,s)
        ∂historyKernel n (frestrictLe n ω) ∂rawLaw θ :=
      lintegral_map hg.lintegral_kernel_prod_right' (measurable_frestrictLe n)
    _ = _ := rfl

lemma raw_integral_prefix_succ (h : ℕ) (θ : SpineType)
    (f : PrefixData (h+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω,f (takePrefix (h+1) ω) ∂rawLaw θ) =
      ∫⁻ p,f p ∂orderedPrefixKernel (h+1) θ := by
  induction h with
  | zero =>
    rw [ordered_integral_one θ f hf,actualStepKernel_apply,←rawLaw_eval_zero θ]
    have hm : Measurable (fun s : SpineStep => f (fun _ : Fin 1 => s)) :=
      hf.comp (measurable_pi_iff.mpr fun _ => measurable_id)
    rw [lintegral_map hm (measurable_pi_apply 0)]
    apply lintegral_congr
    intro ω
    congr 1
    funext i
    have hi : i=0 := Fin.eq_zero i
    subst i
    rfl
  | succ h ih =>
    rw [raw_integral_forward h θ f hf,ordered_integral_forward h θ f hf]
    exact ih _ (measurable_forwardTest h f hf)

lemma rawLaw_cylinders (θ : SpineType) (h : ℕ) :
    (rawLaw θ).map (takePrefix h) = prefixMeasure h θ.val := by
  rw [←orderedPrefixKernel_eq_actual h θ]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_takePrefix h)]
  cases h with
  | zero =>
    rw [orderedPrefixKernel_zero,Kernel.deterministic_apply,lintegral_dirac' _ hf]
    have he : (fun ω : Trajectory => f (takePrefix 0 ω)) =
        fun _ : Trajectory => f (fun i : Fin 0 => Fin.elim0 i) := by
      funext ω
      congr 1
      funext i
      exact Fin.elim0 i
    rw [he,lintegral_const,measure_univ,mul_one]
  | succ h => exact raw_integral_prefix_succ h θ f hf

lemma strictLaw_cylinders (θ : SpineType) (h : ℕ) :
    (strictLaw θ).map (fun ω => takePrefix h ω.val) = prefixMeasure h θ.val := by
  rw [←rawLaw_cylinders θ h,←strictLaw_map θ,
    Measure.map_map (measurable_takePrefix h) measurable_subtype_coe]
  rfl

/-- The exact three-field payload, before the unchanged original record is
imported. θ is any [0,π) type, including zero. -/
theorem actual_spine_source_tuple (θ : SpineType) :
    ∃ μ : Measure (Spine θ.val), IsProbabilityMeasure μ ∧
      ∀ h, μ.map (fun ω => takePrefix h ω.val) = prefixMeasure h θ.val :=
  ⟨strictLaw θ,inferInstance,strictLaw_cylinders θ⟩

end WP.V5.Brownian.BC.SourceConstruction
