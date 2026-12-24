import Papers.WP.Proof.Tight.JointCuspShore
import Papers.WP.Proof.Tight.JointCuspUnfold
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeStableBoundaryRelabel

/-! The two restricted child measures and their physical one-cuff integral.
The order of the boundary variables is fixed separately on the two pieces.
Only measurability for each fixed length is used for the child sets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspKernel

open Set Function MeasureTheory External
open scoped ENNReal
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments CuspDefect CuspShore

variable {g p k n : ℕ}

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

lemma positive_integral (m : ℝ) (hm : 0 ≤ m)
    (K : PositiveLengths 1 → ℝ≥0∞) (hK : AEMeasurable K positiveLengthMeasure)
    (hF : ∀ x, K x ≠ ⊤) (f : ℝ → ℝ)
    (he : ∀ x, (K x).toReal = (Iic m).indicator f (x.val 0)) :
    (∫⁻ x, K x ∂positiveLengthMeasure).toReal = ∫ t in 0..m, f t := by
  rw [← integral_toReal hK (Filter.Eventually.of_forall fun x =>
    lt_top_iff_ne_top.mpr (hF x)), intervalIntegral.integral_of_le hm]
  simp_rw [he]
  let U := {x : Fin 1 → ℝ | ∀ j, 0 < x j}
  have hu : U = {x : Fin 1 → ℝ | 0 < x 0} := by
    ext x
    exact ⟨fun h => h 0, fun h j => by rw [Subsingleton.elim j 0]; exact h⟩
  have hU : MeasurableSet U := by
    rw [hu]
    exact measurableSet_lt measurable_const (measurable_pi_apply 0)
  let T := fun x : Fin 1 → ℝ => (Iic m).indicator f (x 0)
  calc
    _ = ∫ x in U, T x := integral_subtype_comap hU T
    _ = ∫ x, U.indicator T x := (integral_indicator hU).symm
    _ = ∫ t, (Ioc 0 m).indicator f t := by
      rw [← (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).symm.integral_comp']
      apply integral_congr_ae
      filter_upwards with t
      rw [hu]
      change (Ioi 0).indicator ((Iic m).indicator f) t = _
      by_cases h : 0 < t
      · by_cases r : t ≤ m <;> simp [h, r]
      · simp [h]
    _ = _ := integral_indicator measurableSet_Ioc

def Pull (g p k n : ℕ) (A : Fin n → ℝ) (L : Fin p → ℝ)
    (U : Set (actualWPModuli g n A)) : Prop :=
  ∃ e : actualWPModuli g n A ≃ᵐ actualWPModuli g (p + k) (Fin.append L (fun _ => 0)),
    MeasurePreserving e (actualWPModuliMeasure g n A)
      (actualWPModuliMeasure g (p + k) (Fin.append L (fun _ => 0))) ∧
    U = e ⁻¹' jointTightRegions.region g p k L (fun _ => 0)

lemma exists_pull (hs : Stable g n) (A : Fin n → ℝ) (hA : ∀ i, 0 ≤ A i)
    (L : Fin p → ℝ) (e : Fin (p + k) ≃ Fin n)
    (he : A ∘ e = Fin.append L (fun _ => 0)) :
    ∃ U, Pull g p k n A L U := by
  have hn : n = p + k := by simpa using Fintype.card_congr e.symm
  subst n
  obtain ⟨Slices, _⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  obtain ⟨q, hq, _⟩ := native_stable_boundary_relabel W₀ Slices hs A hA e
  have hq' : ∃ f : actualWPModuli g (p + k) A ≃ᵐ actualWPModuli g (p + k) (A ∘ e),
      MeasurePreserving f (actualWPModuliMeasure g (p + k) A)
        (actualWPModuliMeasure g (p + k) (A ∘ e)) := ⟨q, hq⟩
  rw [he] at hq'
  obtain ⟨f, hf⟩ := hq'
  exact ⟨_, f, hf, rfl⟩

lemma measure_pull {A : Fin n → ℝ} {L : Fin p → ℝ} {U : Set (actualWPModuli g n A)}
    (hs : Stable g p) (h : Pull g p k n A L U) :
    MeasurableSet U ∧
      (actualWPModuliMeasure g n A U).toReal =
        tightVolume jointTightRegions g p k L (fun _ => 0) := by
  obtain ⟨e, he, rfl⟩ := h
  have hM : MeasurableSet (jointTightRegions.region g p k L (fun _ => 0)) := by
    rw [region_eq hs L k]
    exact measurable_admissible _ _ _ _
  refine ⟨hM.preimage e.measurable, ?_⟩
  rw [he.measure_preimage hM.nullMeasurableSet]
  rfl

section Children

variable (g : ℕ) (i : Fin p) (J : Finset (Fin k)) (L : Fin p → ℝ)

local notation "D" => cut g i J

def lengths (x : PositiveLengths 1) (c : Fin 2) :=
  inheritedCutLengths (D) c (Fin.append L (fun _ => 0)) x.val

abbrev Child (x : PositiveLengths 1) (c : Fin 2) :=
  actualWPModuli ((D).genus c) ((D).boundaryCount c) (lengths g i J L x c)

abbrev measure (x : PositiveLengths 1) (c : Fin 2) :=
  actualWPModuliMeasure ((D).genus c) ((D).boundaryCount c) (lengths g i J L x c)

def Pieces (x : PositiveLengths 1) (U : ∀ c, Set (Child g i J L x c)) : Prop :=
  Pull 0 3 J.card _ (lengths g i J L x 0) (CuspGluing.sphere (L i) (x.val 0)) (U 0) ∧
  Pull g p (k - J.card) _ (lengths g i J L x 1) (Function.update L i (x.val 0)) (U 1)

lemma exists_pieces (hs : Stable g p) (hL : ∀ j, 0 ≤ L j) (x : PositiveLengths 1) :
    ∃ U, Pieces g i J L x U := by
  obtain ⟨U, hU⟩ := exists_pull (g:=0) (stable g i J hs 0) _
    (inherited_nonneg g i J L hL x 0) _ (inner g i J) (inner_lengths g i J L x.val)
  obtain ⟨V, hV⟩ := exists_pull (g:=g) (stable g i J hs 1) _
    (inherited_nonneg g i J L hL x 1) _ (outer g i J) (outer_lengths g i J L x.val)
  let S : ∀ c, Set (Child g i J L x c) := Fin.cases U (fun j =>
    Fin.cases V (fun a => Fin.elim0 a) j)
  exact ⟨S, hU, hV⟩

lemma measurable_pieces (hs : Stable g p) {x : PositiveLengths 1}
    {U : ∀ c, Set (Child g i J L x c)} (h : Pieces g i J L x U) :
    ∀ c, MeasurableSet (U c) := by
  intro c
  fin_cases c
  · exact (measure_pull (by decide) h.1).1
  · exact (measure_pull hs h.2).1

def test (x : PositiveLengths 1) (U : ∀ c, Set (Child g i J L x c)) :
    (∀ c, Child g i J L x c) → ℝ≥0∞ :=
  if x.val 0 ≤ L i then (Set.pi univ U).indicator (fun _ => 1) else 0

lemma measurable_test (hs : Stable g p) {x : PositiveLengths 1}
    {U : ∀ c, Set (Child g i J L x c)} (h : Pieces g i J L x U) :
    Measurable (test g i J L x U) := by
  unfold test
  split
  · exact measurable_const.indicator
      (MeasurableSet.pi Set.countable_univ (fun c _ => measurable_pieces g i J L hs h c))
  · exact measurable_const

def term (t : ℝ) :=
  t * tightVolume jointTightRegions 0 3 J.card (CuspGluing.sphere (L i) t)
    (fun _ => 0) * tightVolume jointTightRegions g p (k - J.card)
      (Function.update L i t) (fun _ => 0)

def kernel (x : PositiveLengths 1) (U : ∀ c, Set (Child g i J L x c)) :=
  (∫⁻ y, test g i J L x U y ∂Measure.pi (measure g i J L x)) * ENNReal.ofReal (x.val 0)

theorem scalar (hs : Stable g p) (hL : ∀ j, 0 ≤ L j) {x : PositiveLengths 1}
    {U : ∀ c, Set (Child g i J L x c)} (h : Pieces g i J L x U) :
    kernel g i J L x U ≠ ⊤ ∧
      (kernel g i J L x U).toReal = (Iic (L i)).indicator (term g i J L) (x.val 0) := by
  let μ := measure g i J L x
  have hf (c : Fin 2) : μ c univ ≠ ∞ := full_finite (stable g i J hs c)
    (inherited_nonneg g i J L hL x c) _
  let _ (c : Fin 2) : IsFiniteMeasure (μ c) := ⟨lt_top_iff_ne_top.mpr (hf c)⟩
  have hu (c : Fin 2) : μ c (U c) ≠ ∞ :=
    ne_top_of_le_ne_top (hf c) (measure_mono (subset_univ _))
  unfold kernel test
  by_cases hx : x.val 0 ≤ L i
  · rw [ite_eq_left hx, lintegral_indicator
      (MeasurableSet.pi Set.countable_univ (fun c _ => measurable_pieces g i J L hs h c)),
      setLIntegral_one, Measure.pi_pi, Fin.prod_univ_two,
      Set.indicator_of_mem (show x.val 0 ∈ Iic (L i) from hx)]
    refine ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (hu 0) (hu 1)) ENNReal.ofReal_ne_top, ?_⟩
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (x.property 0).le]
    change (μ 0 (U 0)).toReal * (μ 1 (U 1)).toReal * x.val 0 = _
    have h₀ : (μ 0 (U 0)).toReal = _ := (measure_pull (by decide) h.1).2
    have h₁ : (μ 1 (U 1)).toReal = _ := (measure_pull hs h.2).2
    rw [h₀, h₁]
    unfold term
    ring
  · simp [hx]

theorem integral (hs : Stable g p) (hL : ∀ j, 0 ≤ L j)
    {U : ∀ x c, Set (Child g i J L x c)} (h : ∀ x, Pieces g i J L x (U x))
    (hm : AEMeasurable (fun x => kernel g i J L x (U x)) positiveLengthMeasure) :
    (∫⁻ x, kernel g i J L x (U x) ∂positiveLengthMeasure).toReal =
      ∫ t in 0..L i, term g i J L t :=
  positive_integral (L i) (hL i) _ hm (fun x => (scalar g i J L hs hL (h x)).1)
    _ (fun x => (scalar g i J L hs hL (h x)).2)

end Children

end WP.V5.GenuineChildCut.CuspKernel
end
