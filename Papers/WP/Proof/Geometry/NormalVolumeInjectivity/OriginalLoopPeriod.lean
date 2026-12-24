import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.OriginalExponentialSheetShift
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.LocallyFinite

/-! An earliest periodic lift of a simple original return is a genuine
Jordan curve in the velocity disk. -/

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

private theorem exists_circle_of_simple_period {k : ℕ} (hk : 0 < k) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc 0 (k : ℝ))) (hEnds : g 0 = g k)
    (hInj : InjOn g (Ico 0 (k : ℝ))) :
    ∃ c : C(Circle, ℂ), Injective c ∧ range c = g '' Ico 0 (k : ℝ) := by
  let P : ℝ := k
  have hP : 0 < P := by exact Nat.cast_pos.mpr hk
  let _ : Fact (0 < P) := ⟨hP⟩
  let e := AddCircle.homeomorphCircle hP.ne'
  let F := AddCircle.liftIco P 0 g
  have hF : Continuous F := AddCircle.liftIco_zero_continuous hEnds hg
  let c : C(Circle, ℂ) := ⟨F ∘ e.symm, hF.comp e.symm.continuous⟩
  have ha (x : Circle) : ∃ t ∈ Ico 0 P, (t : AddCircle P) = e.symm x :=
    AddCircle.eq_coe_Ico _
  have hEq (t : ℝ) (ht : t ∈ Ico 0 P) : c (e (t : AddCircle P)) = g t := by
    change F (e.symm (e (t : AddCircle P))) = g t
    rw [e.symm_apply_apply]
    exact AddCircle.liftIco_zero_coe_apply ht
  refine ⟨c, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨t, ht, htx⟩ := ha x
    obtain ⟨s, hs, hsy⟩ := ha y
    have hxt : e (t : AddCircle P) = x := by rw [htx, e.apply_symm_apply]
    have hys : e (s : AddCircle P) = y := by rw [hsy, e.apply_symm_apply]
    have hts := hInj ht hs ((hEq t ht).symm.trans (hxt ▸ hxy.trans (hys ▸ hEq s hs)))
    rw [← hxt, ← hys, hts]
  · ext q
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨t, ht, htx⟩ := ha x
      exact ⟨t, ht, by simpa only [htx, e.apply_symm_apply] using (hEq t ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨e (t : AddCircle P), hEq t ht⟩

/-- Place the successive original lifts on adjacent unit subintervals.
A first return has distinct lifts at every parallel phase, so its closed
velocity path gives an injective circle. The genuine sheet shift sends
each piece to its cyclic successor. -/
theorem exists_jordan_of_original_lifted_period
    (hw : SmoothWeight M w) (hComplete : GeodesicallyComplete w) {K R S : ℝ}
    (hK : 0 < K) (hShort : Real.sqrt K * R < Real.pi)
    (hCurv : ∀ q, |gaussianCurvature w q| ≤ K) {p : M}
    {γ : ℝ → M} (hγ : InjOn γ (Ico 0 1))
    {k : ℕ} (hk : 0 < k) {x : ℕ → ℂ} (hxK : x k = x 0)
    (hxInj : InjOn x (Iio k))
    (hStep : ∀ i < k, OriginalLiftedPath w (p := p) S γ (x i) (x (i + 1)))
    (hSR : (tangentBall w p S : Set ℂ) ⊆ tangentBall w p R)
    {T : ℂ → ℂ} (hT0 : T (x 0) = x 1)
    (hTC : ContinuousOn T (tangentBall w p S))
    (hTD : MapsTo T (tangentBall w p S) (tangentBall w p R))
    (hProj : EqOn (exponential w p ∘ T) (exponential w p) (tangentBall w p S)) :
    ∃ c : C(Circle, ℂ), Injective c ∧
      (∀ z, c z ∈ tangentBall w p S) ∧ MapsTo T (range c) (range c) := by
  classical
  let U : Set ℂ := tangentBall w p S
  let D : Set ℂ := tangentBall w p R
  have hB (i : ℕ) (hi : i < k) :
      ∃ b : ℝ → ℂ, ContinuousOn b (Icc 0 1) ∧ b 0 = x i ∧ b 1 = x (i + 1) ∧
        EqOn (exponential w p ∘ b) γ (Icc 0 1) ∧ MapsTo b (Icc 0 1) U := hStep i hi
  choose β hβ hβ0 hβ1 hβE hβU using fun i : Fin k ↦ hB i i.2
  let b (i : ℕ) : ℝ → ℂ := if hi : i < k then β ⟨i, hi⟩ else fun _ ↦ x k
  have hb (i : ℕ) (hi : i < k) : ContinuousOn (b i) (Icc 0 1) := by
    simpa only [b, dite_eq_left hi] using hβ ⟨i, hi⟩
  have hb0 (i : ℕ) (hi : i ≤ k) : b i 0 = x i := by
    by_cases h : i < k
    · simpa only [b, dite_eq_left h] using hβ0 ⟨i, h⟩
    · have he : i = k := le_antisymm hi (Nat.le_of_not_lt h)
      simp only [he, b, lt_irrefl, dite_false]
  have hb1 (i : ℕ) (hi : i < k) : b i 1 = x (i + 1) := by
    simpa only [b, dite_eq_left hi] using hβ1 ⟨i, hi⟩
  have hbE (i : ℕ) (hi : i < k) :
      EqOn (exponential w p ∘ b i) γ (Icc 0 1) := by
    simpa only [b, dite_eq_left hi] using hβE ⟨i, hi⟩
  have hbU (i : ℕ) (hi : i < k) : MapsTo (b i) (Icc 0 1) U := by
    simpa only [b, dite_eq_left hi] using hβU ⟨i, hi⟩
  have hSlice {i : ℕ} {t : ℝ} (ht : t ∈ Icc (i : ℝ) (i + 1)) :
      t - (i : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let g (t : ℝ) : ℂ := b ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ))
  have hgOn {i : ℕ} (hi : i < k) {t : ℝ} (ht : t ∈ Icc (i : ℝ) (i + 1)) :
      g t = b i (t - i) := by
    have ht0 : 0 ≤ t := (Nat.cast_nonneg i).trans ht.1
    rcases lt_or_eq_of_le ht.2 with ht' | ht'
    · have he := (Nat.floor_eq_iff ht0).mpr ⟨ht.1, ht'⟩
      simp only [g, he]
    · have hEq : t = ((i + 1 : ℕ) : ℝ) := by exact_mod_cast ht'
      rw [hEq]
      dsimp only [g]
      rw [Nat.floor_natCast, sub_self, hb0 _ (Nat.succ_le_of_lt hi),
        Nat.cast_add, Nat.cast_one, add_sub_cancel_left, hb1 _ hi]
  have hCover : (⋃ i : Fin k, Icc (i.val : ℝ) (i.val + 1)) = Icc 0 (k : ℝ) := by
    ext t
    constructor
    · intro ht
      obtain ⟨i, hi⟩ := mem_iUnion.mp ht
      exact ⟨(Nat.cast_nonneg i.val).trans hi.1, hi.2.trans (by
        exact_mod_cast Nat.succ_le_of_lt i.2)⟩
    · intro ht
      rcases lt_or_eq_of_le ht.2 with ht' | ht'
      · have hi : ⌊t⌋₊ < k := Nat.floor_lt (by exact_mod_cast ht.1) |>.mpr ht'
        exact mem_iUnion.mpr ⟨⟨⌊t⌋₊, hi⟩, Nat.floor_le ht.1, (Nat.lt_floor_add_one t).le⟩
      · have hi : k - 1 < k := by omega
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hk
        refine mem_iUnion.mpr ⟨⟨k - 1, hi⟩, ?_, ?_⟩
        · change ((k - 1 : ℕ) : ℝ) ≤ t
          linarith
        · change t ≤ ((k - 1 : ℕ) : ℝ) + 1
          linarith
  have hg : ContinuousOn g (Icc 0 (k : ℝ)) := by
    rw [← hCover]
    let piece (i : Fin k) : Set ℝ := Icc (i.val : ℝ) (i.val + 1)
    apply (locallyFinite_of_finite piece).continuousOn_iUnion (fun _ ↦ isClosed_Icc)
    intro i
    exact ((hb i i.2).comp (continuous_id.sub continuous_const).continuousOn
      (fun _ ht ↦ hSlice ht)).congr (fun _ ht ↦ hgOn i.2 ht)
  have hg0 : g 0 = x 0 := by
    simpa only [g, Nat.floor_zero, Nat.cast_zero, sub_self] using hb0 0 hk.le
  have hgk : g k = x k := by simpa only [g, Nat.floor_natCast, sub_self] using hb0 k le_rfl
  have hPhase {t : ℝ} (ht : t ∈ Ico 0 (k : ℝ)) :
      ⌊t⌋₊ < k ∧ t - (⌊t⌋₊ : ℝ) ∈ Ico 0 1 := by
    refine ⟨(Nat.floor_lt (by exact_mod_cast ht.1)).mpr ht.2, ?_, ?_⟩
    · linarith [Nat.floor_le ht.1]
    · linarith [Nat.lt_floor_add_one t]
  have hgInj : InjOn g (Ico 0 (k : ℝ)) := by
    intro s hs t ht he
    let i := ⌊s⌋₊
    let j := ⌊t⌋₊
    let a := s - (i : ℝ)
    let d := t - (j : ℝ)
    obtain ⟨hi, ha⟩ := hPhase hs
    obtain ⟨hj, hd⟩ := hPhase ht
    change b i a = b j d at he
    have hEq : γ a = γ d :=
      (hbE i hi (Ico_subset_Icc_self ha)).symm.trans
        ((congrArg (exponential w p) he).trans (hbE j hj (Ico_subset_Icc_self hd)))
    have had : a = d := hγ ha hd hEq
    rw [← had] at he
    have heqLift := original_lift_eq_of_agree_at w hw hComplete hK hShort hCurv
      (hb i hi) (hb j hj) (hbE i hi) (hbE j hj)
      ((hbU i hi).mono_right hSR) ((hbU j hj).mono_right hSR) (Ico_subset_Icc_self ha) he
    have hxEq := heqLift (show (0 : ℝ) ∈ Icc 0 1 by simp)
    rw [hb0 i hi.le, hb0 j hj.le] at hxEq
    have hij : i = j := hxInj hi hj hxEq
    change s - (i : ℝ) = t - (j : ℝ) at had
    rw [hij] at had
    linarith
  have hEnd : g 0 = g k := hg0.trans (hxK.symm.trans hgk.symm)
  obtain ⟨c, hc, hcRange⟩ := exists_circle_of_simple_period hk hg hEnd hgInj
  have hcU (z : Circle) : c z ∈ U := by
    have hz : c z ∈ g '' Ico 0 (k : ℝ) := hcRange ▸ mem_range_self z
    obtain ⟨t, ht, htz⟩ := hz
    rw [← htz]
    exact hbU _ (hPhase ht).1 (Ico_subset_Icc_self (hPhase ht).2)
  have hShift {i j : ℕ} (hi : i < k) (hj : j < k) (he : T (x i) = x j) :
      EqOn (T ∘ b i) (b j) (Icc 0 1) := by
    refine original_lift_eq_of_agree_at w hw hComplete hK hShort hCurv
      (hTC.comp (hb i hi) (hbU i hi)) (hb j hj) ?_ (hbE j hj)
      (hTD.comp (hbU i hi)) ((hbU j hj).mono_right hSR) (show (0 : ℝ) ∈ Icc 0 1 by simp) ?_
    · intro t ht
      exact (hProj (hbU i hi ht)).trans (hbE i hi ht)
    · simpa only [Function.comp_apply, hb0 i hi.le, hb0 j hj.le] using he
  have hShiftX (i : ℕ) (hi : i < k) : T (x i) = x (i + 1) := by
    induction i with
    | zero => exact hT0
    | succ i ih =>
      have hi' : i < k := (Nat.lt_succ_self i).trans hi
      have he := hShift hi' hi (ih hi') (show (1 : ℝ) ∈ Icc 0 1 by simp)
      simpa only [Function.comp_apply, hb1 i hi', hb1 (i + 1) hi] using he
  refine ⟨c, hc, hcU, ?_⟩
  rw [hcRange]
  rintro _ ⟨t, ht, rfl⟩
  let i := ⌊t⌋₊
  let a := t - (i : ℝ)
  obtain ⟨hi, ha⟩ := hPhase ht
  let j : ℕ := if i + 1 < k then i + 1 else 0
  have hj : j < k := by
    by_cases h' : i + 1 < k <;> simp [j, h', hk]
  have hxj : T (x i) = x j := by
    rw [hShiftX i hi]
    by_cases h' : i + 1 < k
    · simp [j, h']
    · have he : i + 1 = k := by omega
      simp [j, he, hxK]
  have hja : (j : ℝ) + a ∈ Ico 0 (k : ℝ) := by
    have hj' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  refine ⟨(j : ℝ) + a, hja, ?_⟩
  have hja' : (j : ℝ) + a ∈ Icc (j : ℝ) ((j : ℝ) + 1) :=
    ⟨by linarith [ha.1], by linarith [ha.2]⟩
  rw [hgOn hj hja', add_sub_cancel_left]
  exact (hShift hi hj hxj (Ico_subset_Icc_self ha)).symm

end WP.V5.Geometry.ConformalNormal.MetricConstruction
