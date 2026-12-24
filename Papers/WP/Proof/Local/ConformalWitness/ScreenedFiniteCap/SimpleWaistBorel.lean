import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistAxisWindow
import Papers.WP.Proof.Local.DeckPathBorel.Exists
import Papers.WP.Proof.Local.AxisIntersection.Intersection
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! The absence of crossings with non-periodic actual deck translates is a
joint Borel test for simplicity of the physical waist. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.DeckPathBorel WP.V5.Local.AxisIntersection WP.V5.Local.ParabolicCut
open WP.V5.Stage1 WP.V5.Local.Factorial WP.V5.Local.WindowGroup

private theorem axial_translate_eq_conjugate_axis (a b : PSL2)
    (f : ℝ → ℍ) (hf : Isometry f) (P : ℝ) (hP : 0 < P)
    (ht : ∀ t, a • f t = f (t + P)) :
    (fun x : ℍ => b • x) '' axisSet a = axisSet (b * a * b⁻¹) := by
  let g := fun t : ℝ => b • f t
  have hTrans (t : ℝ) : (b * a * b⁻¹) • g t = g (t + P) := by
    simp only [g, mul_smul, inv_smul_smul, ht]
  rw [axisSet_eq_range a f hf P hP ht,
    axisSet_eq_range _ g ((isometry_smul ℍ b).comp hf) P hP hTrans]
  ext x
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨f t, mem_range_self _, rfl⟩

/-- All original axis intersections come from the periods of this deck
element, as an actual group identity. -/
def hasSimpleWaistTrace (Γ : SurfaceGroup) (a : PSL2) : Prop :=
  ∀ b ∈ Γ.val.group, (axisSet a ∩ axisSet (b * a * b⁻¹)).Nonempty →
    ∃ n : ℤ, b = a ^ n

theorem measurableSet_hasSimpleWaistTrace :
    MeasurableSet {p : SurfaceGroup × PSL2 | hasSimpleWaistTrace p.1 p.2} := by
  let X := (SurfaceGroup × PSL2) × PSL2
  have hHit : MeasurableSet {r : X | (axisSet r.1.2 ∩ axisSet (r.2 * r.1.2 * r.2⁻¹)).Nonempty} :=
    measurableSet_axisIntersection_of_measurable _ _ measurable_fst.snd
      ((measurable_snd.mul measurable_fst.snd).mul measurable_snd.inv)
  have hPeriod : MeasurableSet {r : X | ∃ n : ℤ, r.2 = r.1.2 ^ n} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_eq_fun measurable_snd
      ((continuous_zpow n).measurable.comp measurable_fst.snd)
  let A : Set X := {r | (axisSet r.1.2 ∩ axisSet (r.2 * r.1.2 * r.2⁻¹)).Nonempty ∧
    ¬∃ n : ℤ, r.2 = r.1.2 ^ n}
  have hA : MeasurableSet A := hHit.inter hPeriod.compl
  have h := measurableSet_exists_deck Prod.fst measurable_fst A hA
  have he : {p : SurfaceGroup × PSL2 | hasSimpleWaistTrace p.1 p.2} =
      {p : SurfaceGroup × PSL2 | ∃ b : PSL2, b ∈ p.1.val.group ∧ (p, b) ∈ A}ᶜ := by
    ext p
    change (∀ b ∈ p.1.val.group, _ → _) ↔ ¬∃ b : PSL2, b ∈ p.1.val.group ∧ (p, b) ∈ A
    constructor
    · intro hp
      rintro ⟨b, hb, hHit, hn⟩
      exact hn (hp b hb hHit)
    · intro hp b hb hHit
      by_contra h
      exact hp ⟨b, hb, hHit, h⟩
  rw [he]
  exact h.compl

/-- On the true period interval this test is precisely injectivity of the
original projected curve. No coherent subgroup lift is needed. -/
theorem hasSimpleWaistTrace_iff_proj_injective
    (Γ : SurfaceGroup) (a : PSL2) (ha : a ∈ Γ.val.group)
    (f : ℝ → ℍ) (hf : Isometry f) (P : ℝ) (hP : 0 < P)
    (ht : ∀ t, a • f t = f (t + P)) :
    hasSimpleWaistTrace Γ a ↔ InjOn (projection Γ ∘ f) (Ico 0 P) := by
  have hAxis := axisSet_eq_range a f hf P hP ht
  have hImage (g : PSL2) := axial_translate_eq_conjugate_axis a g f hf P hP ht
  let b : Deck Γ := ⟨a, ha⟩
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  constructor
  · intro h s hs t htI he
    obtain ⟨g, hg⟩ := (projection_eq_iff Γ (f s) (f t)).mp he
    have hCommon : (axisSet a ∩ axisSet ((g : PSL2) * a * (g : PSL2)⁻¹)).Nonempty := by
      refine ⟨f t, ?_, ?_⟩
      · rw [hAxis]
        exact mem_range_self _
      · rw [← hImage (g : PSL2), hAxis]
        exact ⟨f s, mem_range_self _, hg⟩
    obtain ⟨n, hn⟩ := h g.val g.property hCommon
    have hShift : t = s + n * P := by
      apply hf.injective
      rw [← psl_zpow_smul_axis a f P ht n s, ← hn]
      exact hg.symm
    have hN : n = 0 := by
      have hS : 0 ≤ s ∧ s < P := hs
      have hT : 0 ≤ t ∧ t < P := htI
      by_contra! hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        have hMul := mul_le_mul_of_nonneg_right h' hP.le
        linarith only [hShift, hS.2, hT.1, hMul]
      · have h' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        have hMul := mul_le_mul_of_nonneg_right h' hP.le
        linarith only [hShift, hT.2, hS.1, hMul]
    simpa only [hN, Int.cast_zero, zero_mul, add_zero] using hShift.symm
  · intro hInj g hg hCross
    rw [← hImage g, hAxis] at hCross
    obtain ⟨q, ⟨s, rfl⟩, fT, ⟨t, rfl⟩, he⟩ := hCross
    change g • f t = f s at he
    let s' := toIcoMod hP 0 s
    let t' := toIcoMod hP 0 t
    let ns := toIcoDiv hP 0 s
    let nt := toIcoDiv hP 0 t
    have hs : f s = a ^ ns • f s' := by
      rw [psl_zpow_smul_axis a f P ht]
      congr 1
      simpa only [ns, s', zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul hP 0 s).symm
    have ht' : f t = a ^ nt • f t' := by
      rw [psl_zpow_smul_axis a f P ht]
      congr 1
      simpa only [nt, t', zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul hP 0 t).symm
    let v : Deck Γ := ⟨g, hg⟩
    have hpS : projection Γ (f s) = projection Γ (f s') := by
      rw [hs]
      exact projection_smul Γ (b ^ ns) (f s')
    have hpT : projection Γ (f t) = projection Γ (f t') := by
      rw [ht']
      exact projection_smul Γ (b ^ nt) (f t')
    have hpG : projection Γ (f s) = projection Γ (f t) := by
      rw [← he]
      exact projection_smul Γ v (f t)
    have hST : s' = t' := hInj (toIcoMod_mem_Ico' hP s) (toIcoMod_mem_Ico' hP t)
      (hpS.symm.trans (hpG.trans hpT))
    have hFix : ((b ^ ns)⁻¹ * v * b ^ nt : Deck Γ) • f s' = f s' := by
      change (((b ^ ns)⁻¹ * v * b ^ nt : Deck Γ) : PSL2) • f s' = f s'
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow, mul_smul]
      change (a ^ ns)⁻¹ • (g • ((a ^ nt) • f s')) = _
      rw [hST, ← ht', he, hs, hST, inv_smul_smul]
    have hOne := IsCancelSMul.eq_one_of_smul hFix
    have hOne' : (a ^ ns)⁻¹ * g * a ^ nt = 1 := congrArg (fun x : Deck Γ => (x : PSL2)) hOne
    refine ⟨ns - nt, ?_⟩
    calc
      g = a ^ ns * ((a ^ ns)⁻¹ * g * a ^ nt) * (a ^ nt)⁻¹ := by group
      _ = a ^ (ns - nt) := by rw [hOne', mul_one, zpow_sub]

/-- The actual translation length, defined by infimizing the original
displacement and agreeing with the real period for every axial element. -/
def pslWaistLength (a : PSL2) : ℝ :=
  sInf (range fun z : ℍ => dist z (a • z))

theorem measurable_pslWaistLength : Measurable pslWaistLength := by
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense ℍ
  apply measurable_of_Iio
  intro L
  have he : pslWaistLength ⁻¹' Iio L =
      ⋃ z ∈ D, {a : PSL2 | dist z (a • z) < L} := by
    ext a
    constructor
    · intro ha
      have h : sInf (range fun z : ℍ => dist z (a • z)) < L := ha
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := exists_lt_of_csInf_lt (range_nonempty _) h
      let U := {z : ℍ | dist z (a • z) < L}
      have hMove : Continuous (fun z : ℍ => a • z) := (isometry_smul ℍ a).continuous
      have hU : IsOpen U := isOpen_lt (continuous_id.dist hMove) continuous_const
      obtain ⟨z, hzU, hzD⟩ := hDense.inter_open_nonempty U hU ⟨w, hw⟩
      exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzD, hzU⟩⟩
    · intro h
      obtain ⟨z, hz⟩ := mem_iUnion.mp h
      obtain ⟨_, hLt⟩ := mem_iUnion.mp hz
      have hB : BddBelow (range fun w : ℍ => dist w (a • w)) := ⟨0, by
        rintro _ ⟨w, rfl⟩
        exact dist_nonneg⟩
      exact (csInf_le hB (mem_range_self z)).trans_lt hLt
  rw [he]
  apply MeasurableSet.biUnion hD
  intro z _
  have hMove : Continuous (fun a : PSL2 => a • z) := continuous_id.smul continuous_const
  exact (isOpen_lt (continuous_const.dist hMove) continuous_const).measurableSet

theorem pslWaistLength_eq_period (a : PSL2) (f : ℝ → ℍ) (hf : Isometry f)
    (P : ℝ) (hP : 0 < P) (ht : ∀ t, a • f t = f (t + P)) :
    pslWaistLength a = P :=
  (psl_period_eq_translationLength a f hf P hP ht).symm

/-- It suffices to look for non-periodic intersections with conjugators in
one bounded window. Both points on the same original waist are brought
into the period interval anchored at the same nearby reference point. -/
theorem hasSimpleWaistTrace_iff_bounded_crossings
    (Γ : SurfaceGroup) (a : PSL2) (ha : a ∈ Γ.val.group)
    (f : ℝ → ℍ) (hf : Isometry f) (P : ℝ) (hP : 0 < P)
    (ht : ∀ t, a • f t = f (t + P))
    (R r : ℝ) (hr : dist UpperHalfPlane.I (f r) ≤ R) :
    hasSimpleWaistTrace Γ a ↔ ∀ b ∈ Γ.val.group, b ∈ window (2 * (R + P)) →
      (axisSet a ∩ axisSet (b * a * b⁻¹)).Nonempty → ∃ n : ℤ, b = a ^ n := by
  have hAxis := axisSet_eq_range a f hf P hP ht
  have hImage (b : PSL2) := axial_translate_eq_conjugate_axis a b f hf P hP ht
  constructor
  · intro h b hb _ hCut
    exact h b hb hCut
  · intro h b hb hCut
    rw [← hImage b, hAxis] at hCut
    obtain ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, he⟩ := hCut
    change b • f t = f s at he
    let s' := toIcoMod hP r s
    let t' := toIcoMod hP r t
    let ns := toIcoDiv hP r s
    let nt := toIcoDiv hP r t
    let b' := (a ^ ns)⁻¹ * b * a ^ nt
    have hb' : b' ∈ Γ.val.group :=
      Γ.val.group.mul_mem (Γ.val.group.mul_mem (Γ.val.group.inv_mem (Γ.val.group.zpow_mem ha ns)) hb)
        (Γ.val.group.zpow_mem ha nt)
    have hs : f s = a ^ ns • f s' := by
      rw [psl_zpow_smul_axis a f P ht]
      congr 1
      simpa only [ns, s', zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul hP r s).symm
    have hT : f t = a ^ nt • f t' := by
      rw [psl_zpow_smul_axis a f P ht]
      congr 1
      simpa only [nt, t', zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul hP r t).symm
    have hEq : b' • f t' = f s' := by
      dsimp only [b']
      rw [mul_smul, mul_smul, ← hT, he, hs, inv_smul_smul]
    have hDist (u : ℝ) (hu : u ∈ Ico r (r + P)) : dist UpperHalfPlane.I (f u) ≤ R + P := by
      have hR := dist_triangle UpperHalfPlane.I (f r) (f u)
      rw [hf.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.1)] at hR
      exact hR.trans (by linarith only [hr, hu.2])
    have hD : displacement b' ≤ 2 * (R + P) := by
      change dist UpperHalfPlane.I (b' • UpperHalfPlane.I) ≤ 2 * (R + P)
      have h := dist_triangle UpperHalfPlane.I (f s') (b' • UpperHalfPlane.I)
      rw [← hEq, (isometry_smul ℍ b').dist_eq, hEq] at h
      exact h.trans (by
        rw [dist_comm (f t')]
        linarith only [hDist s' (toIcoMod_mem_Ico hP r s), hDist t' (toIcoMod_mem_Ico hP r t)])
    have hCommon : (axisSet a ∩ axisSet (b' * a * b'⁻¹)).Nonempty := by
      rw [← hImage b', hAxis]
      exact ⟨f s', mem_range_self _, f t', mem_range_self _, hEq⟩
    obtain ⟨k, hk⟩ := h b' hb' hD hCommon
    refine ⟨ns + k - nt, ?_⟩
    calc
      b = a ^ ns * b' * (a ^ nt)⁻¹ := by dsimp only [b']; group
      _ = a ^ (ns + k - nt) := by rw [hk, zpow_sub, zpow_add]

/-- Simplicity of the actual waist is determined by the same finite ambient
window that records its close lifts and the other side observables. -/
theorem hasSimpleWaistTrace_agrees_of_fullWindow {Γ Δ : SurfaceGroup}
    (m : ℕ) (hWindow : actualFullWindow Γ m = actualFullWindow Δ m)
    (a : PSL2) (hΓ : a ∈ Γ.val.group) (hΔ : a ∈ Δ.val.group)
    (f : ℝ → ℍ) (hf : Isometry f) (P : ℝ) (hP : 0 < P) (ht : ∀ t, a • f t = f (t + P))
    (R r : ℝ) (hr : dist UpperHalfPlane.I (f r) ≤ R) (hBudget : 2 * (R + P) ≤ m) :
    hasSimpleWaistTrace Γ a ↔ hasSimpleWaistTrace Δ a := by
  rw [hasSimpleWaistTrace_iff_bounded_crossings Γ a hΓ f hf P hP ht R r hr,
    hasSimpleWaistTrace_iff_bounded_crossings Δ a hΔ f hf P hP ht R r hr]
  have hGroups (b : PSL2) (hb : b ∈ window (2 * (R + P))) :
      b ∈ Γ.val.group ↔ b ∈ Δ.val.group := by
    have hd : displacement b ≤ m := (show displacement b ≤ _ from hb).trans hBudget
    have h := Finset.ext_iff.mp (congrArg Configuration.atoms hWindow) b
    simpa only [mem_actualFullWindow, hd, and_true] using h
  exact ⟨fun h b hb hD => h b ((hGroups b hD).mpr hb) hD,
    fun h b hb hD => h b ((hGroups b hD).mp hb) hD⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
