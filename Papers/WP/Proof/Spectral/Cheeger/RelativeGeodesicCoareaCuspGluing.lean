import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaFramedProfile
import Papers.WP.Proof.Geometry.CuspClassDeformations

/-! Cutoffs on the original cusp class charts of a single orbit surface.
The cutoff is identically one across the original horocycle seams. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set
open scoped _root_.Topology UpperHalfPlane MatrixGroups
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4)

local notation "cuspClassBase" => fun c => cuspCutHeight (cuspClassShift Γ c) e

def orbitCuspTailChart (c : ParabolicCuspClass Γ) :
    AddCircle (cuspClassShift Γ c) × Ici (cuspClassBase c) ≃ₜ closure (cuspClassRegionAt Γ e c) :=
  (actualClosedTailHomeomorph Γ (cuspClassPrimitive Γ c).val (cuspClassPrimitive Γ c).property
    (cuspClassFrame Γ c) (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
    (cuspClassShift_ne_zero Γ c) e he hequarter).trans
      (Homeomorph.setCongr (congrArg closure (cuspClassRegionAt_representative Γ e c).symm))

theorem orbitCuspTailChart_mem_iff (c : ParabolicCuspClass Γ)
    (r : AddCircle (cuspClassShift Γ c) × Ici (cuspClassBase c)) :
    (orbitCuspTailChart Γ e he hequarter c r).val ∈ cuspClassRegionAt Γ e c ↔
      cuspClassBase c < r.2.val := by
  change (actualClosedTailHomeomorph Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e he hequarter r).val ∈
      cuspClassRegionAt Γ e c ↔ _
  rw [cuspClassRegionAt_representative]
  exact actualClosedTailHomeomorph_mem Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e he hequarter r

theorem orbitCuspTailChart_project (c : ParabolicCuspClass Γ) (z : ℍ)
    (hz : cuspClassBase c ≤ (cuspCoordinates (cuspClassFrame Γ c) z).2) :
    (orbitCuspTailChart Γ e he hequarter c
      (((cuspCoordinates (cuspClassFrame Γ c) z).1 : AddCircle (cuspClassShift Γ c)),
        ⟨(cuspCoordinates (cuspClassFrame Γ c) z).2, hz⟩)).val = OrbitSurface.projection Γ z := by
  change cuspInclusion Γ (cuspClassPrimitive Γ c).val
    ((parabolicQuotientHomeomorph (cuspClassFrame Γ c) (cuspClassPrimitive Γ c).val
      (cuspClassShift Γ c) (cuspClassFrame_form Γ c)).symm
      ((parabolicQuotientHomeomorph (cuspClassFrame Γ c) (cuspClassPrimitive Γ c).val
        (cuspClassShift Γ c) (cuspClassFrame_form Γ c)) (OrbitSurface.projection _ z))) = _
  rw [Homeomorph.symm_apply_apply, cuspInclusion_projection]

/-- Height thresholds start strictly above the outer seam. -/
def orbitCuspCutoffHeight (c : ParabolicCuspClass Γ) (n : ℕ) : ℝ := cuspClassBase c + n + 1

def orbitCuspCutoffInTail (w : ℝ) (n : ℕ) (c : ParabolicCuspClass Γ)
    (x : closure (cuspClassRegionAt Γ e c)) : ℝ :=
  cuspLogCutoff w (orbitCuspCutoffHeight Γ e c n)
    (0, Real.exp ((orbitCuspTailChart Γ e he hequarter c).symm x).2.val)

/-- The original genuine cusp tails specify one cutoff on the orbit surface. -/
def orbitCuspCutoff (w : ℝ) (n : ℕ) (x : OrbitSurface Γ) : ℝ := by
  classical
  exact if h : ∃ c, x ∈ cuspClassRegionAt Γ e c then
    orbitCuspCutoffInTail Γ e he hequarter w n h.choose ⟨x, subset_closure h.choose_spec⟩ else 1

theorem orbitCuspCutoff_of_notMem (w : ℝ) (n : ℕ) (x : OrbitSurface Γ)
    (h : ¬ ∃ c, x ∈ cuspClassRegionAt Γ e c) : orbitCuspCutoff Γ e he hequarter w n x = 1 := by
  simp only [orbitCuspCutoff, dite_eq_right h]

theorem orbitCuspCutoff_of_mem (w : ℝ) (n : ℕ) (c : ParabolicCuspClass Γ)
    (x : OrbitSurface Γ) (hx : x ∈ cuspClassRegionAt Γ e c) :
    orbitCuspCutoff Γ e he hequarter w n x =
      orbitCuspCutoffInTail Γ e he hequarter w n c ⟨x, subset_closure hx⟩ := by
  have h : ∃ d, x ∈ cuspClassRegionAt Γ e d := ⟨c, hx⟩
  have hc : h.choose = c := by
    by_contra hne
    exact Set.disjoint_left.mp (cuspClassClosedTails_pairwiseDisjoint Γ e he hequarter hne)
      (subset_closure h.choose_spec) (subset_closure hx)
  have hsame (d : ParabolicCuspClass Γ) (hd : x ∈ cuspClassRegionAt Γ e d) (heq : d = c) :
      orbitCuspCutoffInTail Γ e he hequarter w n d ⟨x, subset_closure hd⟩ =
        orbitCuspCutoffInTail Γ e he hequarter w n c ⟨x, subset_closure hx⟩ := by
    subst d
    rfl
  simpa only [orbitCuspCutoff, dite_eq_left h] using hsame h.choose h.choose_spec hc

theorem orbitCuspCutoff_bounds (w : ℝ) (n : ℕ) (x : OrbitSurface Γ) :
    orbitCuspCutoff Γ e he hequarter w n x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ∃ c, x ∈ cuspClassRegionAt Γ e c
  · obtain ⟨c, hc⟩ := h
    rw [orbitCuspCutoff_of_mem Γ e he hequarter w n c x hc]
    exact cuspLogCutoff_bounds _ _ _
  · rw [orbitCuspCutoff_of_notMem Γ e he hequarter w n x h]
    norm_num

def orbitCuspTall (c : ParabolicCuspClass Γ) (t : ℝ) : Set (OrbitSurface Γ) :=
  (fun r => (orbitCuspTailChart Γ e he hequarter c r).val) '' {r | t ≤ r.2.val}

theorem isClosed_orbitCuspTall (c : ParabolicCuspClass Γ) (t : ℝ) :
    IsClosed (orbitCuspTall Γ e he hequarter c t) := by
  have hc := isClosed_closure (s := cuspClassRegionAt Γ e c)
  apply (hc.isClosedEmbedding_subtypeVal.comp
    (orbitCuspTailChart Γ e he hequarter c).isClosedEmbedding).isClosedMap
  exact isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)

theorem orbitCuspTall_subset (c : ParabolicCuspClass Γ) {t : ℝ} (ht : cuspClassBase c < t) :
    orbitCuspTall Γ e he hequarter c t ⊆ cuspClassRegionAt Γ e c := by
  rintro x ⟨r, hr, rfl⟩
  exact (orbitCuspTailChart_mem_iff Γ e he hequarter c r).mpr (ht.trans_le hr)

theorem orbitCuspCutoff_eq_one_off_tall (w : ℝ) (hw : 0 < w) (n : ℕ) (x : OrbitSurface Γ)
    (h : x ∉ ⋃ c, orbitCuspTall Γ e he hequarter c (orbitCuspCutoffHeight Γ e c n)) :
    orbitCuspCutoff Γ e he hequarter w n x = 1 := by
  by_cases hU : ∃ c, x ∈ cuspClassRegionAt Γ e c
  · obtain ⟨c, hc⟩ := hU
    rw [orbitCuspCutoff_of_mem Γ e he hequarter w n c x hc]
    let y := (orbitCuspTailChart Γ e he hequarter c).symm ⟨x, subset_closure hc⟩
    apply cuspLogCutoff_eq_one hw
    change Real.log (Real.exp y.2.val) ≤ _
    rw [Real.log_exp]
    by_contra! hy
    apply h
    apply mem_iUnion.mpr
    refine ⟨c, y, hy.le, ?_⟩
    exact congrArg Subtype.val ((orbitCuspTailChart Γ e he hequarter c).apply_symm_apply _)
  · exact orbitCuspCutoff_of_notMem Γ e he hequarter w n x hU

/-- Continuity across every actual horocycle follows from a common open region
on which the glued cutoff is identically one. -/
theorem continuous_orbitCuspCutoff [Finite (ParabolicCuspClass Γ)]
    (w : ℝ) (hw : 0 < w) (n : ℕ) : Continuous (orbitCuspCutoff Γ e he hequarter w n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hU : ∃ c, x ∈ cuspClassRegionAt Γ e c
  · obtain ⟨c, hc⟩ := hU
    let U := cuspClassRegionAt Γ e c
    have hcont : ContinuousOn (orbitCuspCutoff Γ e he hequarter w n) U := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have heq : U.domRestrict (orbitCuspCutoff Γ e he hequarter w n) =
          fun p => orbitCuspCutoffInTail Γ e he hequarter w n c
            ⟨p.val, subset_closure p.property⟩ :=
        funext fun p => orbitCuspCutoff_of_mem Γ e he hequarter w n c p.val p.property
      rw [heq]
      simp only [orbitCuspCutoffInTail, cuspLogCutoff, Real.log_exp]
      have hheight : Continuous (fun p : U => ((orbitCuspTailChart Γ e he hequarter c).symm
          ⟨p.val, subset_closure p.property⟩).2.val) :=
        (continuous_subtype_val.comp continuous_snd).comp
          ((orbitCuspTailChart Γ e he hequarter c).symm.continuous.comp
            (continuous_subtype_val.subtype_mk _))
      exact continuous_const.sub (Real.smoothTransition.continuous.comp
        ((hheight.sub continuous_const).div_const _))
    exact hcont.continuousAt ((isOpen_cuspClassRegionAt Γ e c).mem_nhds hc)
  · let T := ⋃ c, orbitCuspTall Γ e he hequarter c (orbitCuspCutoffHeight Γ e c n)
    have hT : IsClosed T := isClosed_iUnion_of_finite fun c =>
      isClosed_orbitCuspTall Γ e he hequarter c _
    have hx : x ∈ Tᶜ := by
      intro hh
      obtain ⟨c, hc⟩ := mem_iUnion.mp hh
      apply hU
      exact ⟨c, orbitCuspTall_subset Γ e he hequarter c (by
        unfold orbitCuspCutoffHeight
        linarith [Nat.cast_nonneg (α := ℝ) n]) hc⟩
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [hT.isOpen_compl.mem_nhds hx] with p hp
    exact orbitCuspCutoff_eq_one_off_tall Γ e he hequarter w hw n p hp

theorem orbitCuspCutoff_eventually_one (w : ℝ) (hw : 0 < w) (x : OrbitSurface Γ) :
    ∀ᶠ n : ℕ in atTop, orbitCuspCutoff Γ e he hequarter w n x = 1 := by
  by_cases hU : ∃ c, x ∈ cuspClassRegionAt Γ e c
  · obtain ⟨c, hc⟩ := hU
    let s := ((orbitCuspTailChart Γ e he hequarter c).symm ⟨x, subset_closure hc⟩).2.val
    obtain ⟨N, hN⟩ := exists_nat_ge (s - cuspClassBase c)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [orbitCuspCutoff_of_mem Γ e he hequarter w n c x hc]
    apply cuspLogCutoff_eq_one hw
    change Real.log (Real.exp s) ≤ cuspClassBase c + n + 1
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.log_exp]
    linarith
  · exact Eventually.of_forall fun n => orbitCuspCutoff_of_notMem Γ e he hequarter w n x hU

end WP.Spectral.RelativeGeodesic
