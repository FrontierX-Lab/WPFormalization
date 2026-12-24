import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNestedFrickeMean
import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry

/-! Positive physical waist length and a positive local displacement gap
eventually place every fixed original root inside its unscreened cutoff. -/

noncomputable section
set_option autoImplicit false

open Set Metric Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.Joint WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Stage1
open WP.Geometry.HyperbolicDirichlet

/-- Every fixed lifted root eventually avoids the actual deep horocusps in
any discrete free native quotient. The lower bound uses its same lift. -/
theorem eventually_not_groupDeepCusp (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (x : ℍ) :
    ∀ᶠ i : ℕ in atTop, ¬ groupDeepCusp Γ x (i : ℝ) := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let : IsCancelSMul (Deck Γ) ℍ :=
    CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l
  let δ := displacementGap l.group x
  have hδ : 0 < δ := displacementGap_pos l.group x
  have he : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hs : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)) / 2) atTop (𝓝 0) := by
    simpa only [zero_div] using he.div_const 2
  have ht : Tendsto (fun n : ℕ => 2 * Real.arsinh (Real.exp (-(n : ℝ)) / 2)) atTop (𝓝 0) := by
    simpa only [Real.arsinh_zero,mul_zero,Function.comp_def] using
      ((Real.continuous_arsinh.continuousAt.tendsto.comp hs).const_mul 2)
  filter_upwards [ht.eventually_lt_const hδ] with i hi
  rintro ⟨a,ha,ha1,_,hd⟩
  let a' : Deck Γ := ⟨a,ha⟩
  let b := l.equivalence.symm a'
  have h1 : b ≠ 1 := by
    intro hb
    have ha' : a' = 1 := by
      rw [← l.equivalence.apply_symm_apply a']
      change l.equivalence b = 1
      rw [hb,map_one]
    exact ha1 (congrArg Subtype.val ha')
  have hAct : a • x = (b : SL(2, ℝ)) • x := by
    rw [← CoherentLift.lift_action (Deck Γ) l b]
    change a • x = ((l.equivalence (l.equivalence.symm a') : Deck Γ) : PSL2) • x
    rw [l.equivalence.apply_symm_apply]
  exact ((displacementGap_le_mover l.group x b h1).not_gt)
    ((hAct ▸ hd).trans hi)

/-- An exhausted physical Fricke class with the right finite side enters
one of the nested exact root counts. No change of representative is needed
when the retained window budgets diverge. -/
theorem eventually_intrinsicRootFrickeWaist_of_exhausted_class
    {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n) (Z : Set (Fin n))
    (σ : ℕ → Set (TotalModuli S Z)) (hσ : Monotone σ)
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (a : PSL2)
    (p : WaistSideRoot) (hp : p.val = ((Γ,a),UpperHalfPlane.I))
    (k : ℕ) (L : ℝ) (D : ℕ → ℝ) (hBudget : ∀ i : ℕ, (i : ℝ) ≤ D i)
    (hPrim : IsPrimitiveIn Γ.val.group a) (hSimple : hasSimpleWaistTrace Γ a)
    (hSep : waistSeparates p) (hLength : 0 < pslWaistLength a ∧ pslWaistLength a ≤ L)
    (hCusps : hasAtLeastCuspClasses (waistSideGroup p) k ∧
      ¬hasAtLeastCuspClasses (waistSideGroup p) (k+1))
    (hArea : waistOpenSideArea Γ a UpperHalfPlane.I ≠ ⊤)
    (hModuli : ∃ i, groupInFrickeScreen S Z (σ i) (waistSideGroup p)) :
    ∀ᶠ i : ℕ in atTop, intrinsicRootFrickeWaist S Z (σ i) k
      (1 / ((i : ℝ)+1)) L (i : ℝ) (2*D i+L) Γ a := by
  obtain ⟨q,hq⟩ := hModuli
  have hd : Tendsto (fun i : ℕ => 1 / ((i : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨B,hB⟩ := exists_nat_gt (displacement a)
  let lab : SL2Lift (Deck p.val.1.1) := hp ▸ l
  let lSide := waistSideInheritedLift p lab
  have hDepth := eventually_not_groupDeepCusp (waistSideGroup p) lSide p.val.2
  filter_upwards [hd.eventually_lt_const hLength.1,hDepth,
    eventually_ge_atTop q,eventually_ge_atTop B] with i hPos hT hq' hB'
  have hNat : (B : ℝ) ≤ (i : ℝ) := by exact_mod_cast hB'
  have hDisp : displacement a ≤ 2*D i+L := by
    have hN : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith [hBudget i,hLength.1,hLength.2]
  refine ⟨hDisp,p,hp,?_⟩
  apply (intrinsicFrickeScreenedSide_iff_reflected S Z (σ i) k
    (1 / ((i : ℝ)+1)) L (i : ℝ) p).mpr
  left
  obtain ⟨ρ,hρ,hΓ⟩ := hq
  have hs : frickeScreenedSide S Z (σ i) k (1 / ((i : ℝ)+1)) L (i : ℝ) p := by
    refine ⟨?_,?_,hSep,?_,hCusps,?_,⟨ρ,hσ hq' hρ,hΓ⟩,hT⟩ <;>
      rw [hp]
    · exact hPrim
    · exact hSimple
    · exact ⟨hPos.le,hLength.2⟩
    · exact hArea
  exact hs

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
