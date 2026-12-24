import Papers.WP.Proof.Geometry.ActualCuspCutoff.GraphPlateau

/-! The finite unit-conductance Dirichlet principle for the network in
Appendix N.3. Its minimizer is constructed by compactness of the actual
voltage cube, including the all-vertices-supported case. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set SimpleGraph
open scoped Classical BigOperators ENNReal

namespace WP.V5.Spectral.PlanarCutoffs

universe u

variable {V : Type u} [Fintype V]

/-- Unit boundary voltage at the chosen vertex and zero on the grounded
complement of `B`. The physical potential lies in the closed unit cube. -/
def dirichletPotentials (root : V) (B : Finset V) : Set (V → ℝ) :=
  {f | (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧ f root = 1 ∧ ∀ v ∉ B, f v = 0}

omit [Fintype V] in
lemma dirichlet_potentials_compact (root : V) (B : Finset V) :
    IsCompact (dirichletPotentials root B) := by
  let cube : Set (V → ℝ) := {f | ∀ v, f v ∈ Icc (0:ℝ) 1}
  let core : Set (V → ℝ) := {f | f root = 1}
  let ground : Set (V → ℝ) := ⋂ v : {v : V // v ∉ B}, {f | f v.val = 0}
  have hc : IsCompact cube := isCompact_pi_infinite fun _ => isCompact_Icc
  have hr : IsClosed core := isClosed_eq (continuous_apply root) continuous_const
  have hg : IsClosed ground := isClosed_iInter
    (fun v => isClosed_eq (continuous_apply v.val) continuous_const)
  have he : dirichletPotentials root B = cube ∩ (core ∩ ground) := by
    ext f
    simp only [dirichletPotentials,mem_ofPred_eq,cube,core,ground,mem_inter_iff,mem_Icc,mem_iInter,
      Subtype.forall]
  rw [he]
  exact hc.inter_right (hr.inter hg)

omit [Fintype V] in
lemma dirichlet_potentials_nonempty {root : V} {B : Finset V} (hroot : root ∈ B) :
    (dirichletPotentials root B).Nonempty := by
  refine ⟨fun v => if v = root then 1 else 0,?_,by simp,?_⟩
  · intro v
    by_cases eq : v = root <;> simp [eq]
  · intro v hv
    have hn : v ≠ root := fun he => hv (he.symm ▸ hroot)
    simp [hn]

lemma graph_energy_continuous (G : SimpleGraph V) : Continuous (graphEnergy G) := by
  apply continuous_finsetSum
  intro edge _he
  induction edge using Sym2.inductionOn with
  | _ a b =>
    change Continuous (fun f : V → ℝ => (f a - f b)^2)
    fun_prop

/-- Variational effective conductance for the original unit conductances. -/
def effectiveConductance (G : SimpleGraph V) (root : V) (B : Finset V) : ℝ :=
  sInf (graphEnergy G '' dirichletPotentials root B)

/-- The effective resistance from `root` to the literal grounded complement.
A zero-conductance component has infinite resistance, while a grounded
root has resistance zero. -/
def effectiveResistance (G : SimpleGraph V) (root : V) (B : Finset V) : ℝ≥0∞ :=
  if root ∈ B then (ENNReal.ofReal (effectiveConductance G root B))⁻¹ else 0

/-- The actual finite graph Dirichlet minimizer realizes the variational
effective conductance with the original energy, not an assumed voltage. -/
theorem effective_conductance_minimizer (G : SimpleGraph V) {root : V} {B : Finset V}
    (hroot : root ∈ B) :
    ∃ f ∈ dirichletPotentials root B, graphEnergy G f = effectiveConductance G root B := by
  obtain ⟨f,hf,hmin⟩ := (dirichlet_potentials_compact root B).exists_isMinOn
    (dirichlet_potentials_nonempty hroot) (graph_energy_continuous G).continuousOn
  have hleast : IsLeast (graphEnergy G '' dirichletPotentials root B) (graphEnergy G f) :=
    ⟨mem_image_of_mem _ hf,by rintro _ ⟨g,hg,rfl⟩; exact hmin hg⟩
  exact ⟨f,hf,hleast.csInf_eq.symm⟩

theorem effective_resistance_univ (G : SimpleGraph V) (root : V) :
    effectiveResistance G root Finset.univ = ⊤ := by
  have hone : (fun _ : V => (1:ℝ)) ∈ dirichletPotentials root Finset.univ := by
    simp [dirichletPotentials]
  have hzero : graphEnergy G (fun _ => (1:ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro edge _
    induction edge using Sym2.inductionOn with
    | _ a b => simp
  have hl : IsLeast (graphEnergy G '' dirichletPotentials root Finset.univ) 0 := by
    constructor
    · exact ⟨fun _ => 1,hone,hzero⟩
    · rintro _ ⟨f,_,rfl⟩
      exact graph_energy_nonneg G f
  rw [effectiveResistance,ite_eq_left (Finset.mem_univ _),effectiveConductance,hl.csInf_eq,
    ENNReal.ofReal_zero,ENNReal.inv_zero]

/-- A large effective resistance provides the exact low-energy unit
potential used by the article. No assumption on the cardinal of the
grounded complement is needed. -/
theorem potential_of_large_resistance (G : SimpleGraph V) (root : V)
    (B : Finset V) (r : ℝ) (hr : 0 < r)
    (hres : ENNReal.ofReal r ≤ effectiveResistance G root B) :
    ∃ f ∈ dirichletPotentials root B, graphEnergy G f ≤ r⁻¹ := by
  have hroot : root ∈ B := by
    by_contra hn
    rw [effectiveResistance,ite_eq_right hn] at hres
    exact ((ENNReal.ofReal_pos.mpr hr).not_ge hres).elim
  obtain ⟨f,hf,he⟩ := effective_conductance_minimizer G hroot
  refine ⟨f,hf,?_⟩
  rw [effectiveResistance,ite_eq_left hroot,←he] at hres
  have h := ENNReal.inv_le_inv.mpr hres
  simpa only [inv_inv,←ENNReal.ofReal_inv_of_pos hr] using
    (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr hr.le)).mp
      (by simpa only [inv_inv,←ENNReal.ofReal_inv_of_pos hr] using h)

/-- Same finite graph cutoff as Step 4, now starting from the effective
resistance rather than an abstract supplied voltage. The threshold is
chosen before all graphs and all support sets. -/
theorem resistance_graph_plateau_of_log_budget (m : ℕ) (c u : ℝ) (hc : 0 < c)
    (hLog : 0 < Real.log u) (hBudget : 4*(m:ℝ) ≤ c * Real.log u)
    (G : SimpleGraph V) (root : V) (B : Finset V)
    (hRes : ENNReal.ofReal (c * Real.log u) ≤ effectiveResistance G root B) :
    ∃ f : V → ℝ, (∀ v,0 ≤ f v ∧ f v ≤ 1) ∧
      (∀ v ∉ B,f v = 0) ∧ (∀ v, G.edist root v ≤ m → f v = 1) ∧
      graphEnergy G f ≤ (4/c) / Real.log u := by
  have hr : 0 < c * Real.log u := mul_pos hc hLog
  obtain ⟨h,⟨hunit,hroot,hB⟩,hE⟩ :=
    potential_of_large_resistance G root B (c * Real.log u) hr hRes
  have hsmall : (m:ℝ)*graphEnergy G h ≤ 1/4 := by
    apply (mul_le_mul_of_nonneg_left hE (by positivity)).trans
    rw [←div_eq_mul_inv]
    exact (div_le_iff₀ hr).mpr (by linarith)
  obtain ⟨f,hf,hfB,hfm,hfo⟩ := graph_plateau root B m h hunit hroot hB hsmall
  refine ⟨f,hf,hfB,hfm,(hfo.trans (mul_le_mul_of_nonneg_left hE (by norm_num))).trans_eq ?_⟩
  field_simp [hc.ne',hLog.ne']

/-- The threshold for the plateau is independent of the graph. -/
theorem resistance_graph_plateau (m : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u ≥ u₀, ∀ (G : SimpleGraph V) (root : V) (B : Finset V),
      ENNReal.ofReal (c * Real.log u) ≤ effectiveResistance G root B →
      ∃ f : V → ℝ, (∀ v,0 ≤ f v ∧ f v ≤ 1) ∧
        (∀ v ∉ B,f v = 0) ∧ (∀ v, G.edist root v ≤ m → f v = 1) ∧
        graphEnergy G f ≤ (4/c) / Real.log u := by
  let z : ℝ := 4*(m:ℝ)/c+1
  have hz : 0 < z := by dsimp [z]; positivity
  refine ⟨Real.exp z,Real.one_lt_exp_iff.mpr hz,?_⟩
  intro u hu G root B hRes
  have hLog := Real.log_le_log (Real.exp_pos z) hu
  rw [Real.log_exp] at hLog
  have hBudget : 4*(m:ℝ) ≤ c * Real.log u := by
    have hh : 4*(m:ℝ)/c ≤ Real.log u := by dsimp only [z] at hLog; linarith
    exact (div_le_iff₀ hc).mp hh |>.trans_eq (mul_comm _ _)
  exact resistance_graph_plateau_of_log_budget m c u hc (hz.trans_le hLog) hBudget G root B hRes

end WP.V5.Spectral.PlanarCutoffs
