import Papers.WP.Proof.Analysis.Painleve.CCH.ActualRadiusFiveSchwarzBound
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualOriginalAdjacentPeriodLowerBound

/-! Small actual image values force approach to the genuine two boundary
endpoints.  The proof uses the already constructed closed-upper extension. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveEndpointInverse
open Complex Set Filter Metric MeasureTheory
open PainleveRadiusFive PainleveGlobalPeriods PainleveUnboundedSchwarz
open PainleveGlobalUnivalence PainleveAdjacentPeriod PainleveOriginalSchwarz
open PainleveSchwarzMiddle PainleveNote9FullDomain
open WP.Topology.JordanDisk
open scoped _root_.Topology

lemma originalCurve_zero : (0 : ℂ) ∈ originalSchwarzCurve := by
  apply Or.inl
  norm_num [middleUpperSemicircle]

lemma globalOriginalSchwarz_ne_zero {s : ℂ} (hs : 0 < s.im) :
    globalOriginalSchwarz s ≠ 0 := by
  have hd : globalOriginalSchwarz s ∈ boundedJordanDomain originalSchwarzCurve := by
    rw [← globalOriginalSchwarz_image]
    exact ⟨s, hs, rfl⟩
  change WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph (globalOriginalSchwarz s) ∈
    Schoenflies.inside (WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph ''
      originalSchwarzCurve) at hd
  intro he
  rw [he] at hd
  exact Schoenflies.inside_subset_compl hd ⟨0, originalCurve_zero, rfl⟩

lemma realSchwarzBoundary_zero : realSchwarzBoundary 0 = 0 := by
  rw [realBoundary_middle (by norm_num [middleClosed])]
  exact middleSchwarz_endpoints.2

lemma realSchwarzBoundary_eq_zero_iff (x : ℝ) : realSchwarzBoundary x = 0 ↔ x = 0 := by
  rw [← realSchwarzBoundary_zero]
  exact realBoundary_injective.eq_iff

/-- The outside value is only a totalization; continuity is asserted on Dbar. -/
def endpointClosedSchwarz (s : ℂ) : ℂ :=
  if h : 0 ≤ s.im then closedUpperSchwarz ⟨s, h⟩ else 0

lemma endpointClosedSchwarz_formula {s : ℂ} (hs : 0 ≤ s.im) :
    endpointClosedSchwarz s = closedUpperSchwarz ⟨s, hs⟩ := by
  simp only [endpointClosedSchwarz, dite_eq_left hs]

lemma endpointClosedSchwarz_interior {s : ℂ} (hs : 0 < s.im) :
    endpointClosedSchwarz s = globalOriginalSchwarz s := by
  rw [endpointClosedSchwarz_formula hs.le, closedUpperSchwarz_interior _ hs]

lemma endpointClosedSchwarz_continuousOn :
    ContinuousOn endpointClosedSchwarz originalClosedDomain := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let f : originalClosedDomain → ClosedUpperHalfPlane := fun s => ⟨s, s.property.1⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have he : (fun s : originalClosedDomain => endpointClosedSchwarz s) =
      fun s => closedUpperSchwarz (f s) := by
    funext s
    exact endpointClosedSchwarz_formula s.property.1
  change Continuous (fun s : originalClosedDomain => endpointClosedSchwarz s)
  rw [he]
  exact closedUpperSchwarz_continuous.comp hf

lemma endpointClosedSchwarz_eq_zero_iff {s : ℂ} (hs : s ∈ originalClosedDomain) :
    endpointClosedSchwarz s = 0 ↔ s = 0 := by
  by_cases hp : 0 < s.im
  · rw [endpointClosedSchwarz_interior hp]
    constructor
    · exact fun he => (globalOriginalSchwarz_ne_zero hp he).elim
    · intro he
      simp [he] at hp
  · have hr := closedUpper_real ⟨s, hs.1⟩ hp
    change s = (s.re : ℂ) at hr
    rw [endpointClosedSchwarz_formula hs.1]
    simp only [closedUpperSchwarz, ite_eq_right hp]
    rw [realSchwarzBoundary_eq_zero_iff]
    constructor
    · intro he
      rw [hr, he]
      simp
    · intro he
      rw [he]
      simp

lemma endpointClosedSchwarz_eq_one_iff {s : ℂ} (hs : s ∈ originalClosedDomain) :
    endpointClosedSchwarz s = 1 ↔ s = -4 / 3 := by
  rw [endpointClosedSchwarz_formula hs.1]
  exact closedUpperSchwarz_eq_one_iff hs

def endpointCaptureCutoff (δ : ℝ) (c : ℂ) : Set ℂ :=
  originalClosedDomain ∩ {s | ‖s‖ ≤ 5} ∩ {s | δ ≤ ‖s - c‖}

lemma endpointCaptureCutoff_compact (δ : ℝ) (c : ℂ) :
    IsCompact (endpointCaptureCutoff δ c) := by
  apply (originalClosedDomain_compact.inter_right
    (isClosed_le continuous_norm continuous_const)).inter_right
  exact isClosed_le continuous_const ((continuous_id.sub continuous_const).norm)

lemma actual_endpoints_compact_separation (δ : ℝ) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ ∀ s ∈ originalClosedDomain, ‖s‖ ≤ 5 →
      (δ ≤ ‖s‖ → e ≤ ‖endpointClosedSchwarz s‖) ∧
      (δ ≤ ‖s + 4 / 3‖ → e ≤ ‖endpointClosedSchwarz s - 1‖) := by
  obtain ⟨e0, he0, hb0⟩ := (endpointCaptureCutoff_compact δ 0).exists_forall_le'
    (endpointClosedSchwarz_continuousOn.norm.mono
      (inter_subset_left.trans inter_subset_left)) (a := (0 : ℝ)) (by
      intro s hs
      apply norm_pos_iff.mpr
      intro he
      have hz := (endpointClosedSchwarz_eq_zero_iff hs.1.1).mp he
      have hh := hs.2
      change δ ≤ ‖s - 0‖ at hh
      simp only [hz, sub_self, norm_zero] at hh
      linarith)
  obtain ⟨e1, he1, hb1⟩ := (endpointCaptureCutoff_compact δ (-4 / 3)).exists_forall_le'
    ((endpointClosedSchwarz_continuousOn.sub
      (show ContinuousOn (fun _ : ℂ => (1 : ℂ)) originalClosedDomain from
        continuousOn_const)).norm.mono
      (inter_subset_left.trans inter_subset_left)) (a := (0 : ℝ)) (by
      intro s hs
      apply norm_pos_iff.mpr
      intro he
      have hz := (endpointClosedSchwarz_eq_one_iff hs.1.1).mp (sub_eq_zero.mp he)
      have hh := hs.2
      change δ ≤ ‖s - (-4 / 3 : ℂ)‖ at hh
      simp only [hz, sub_self, norm_zero] at hh
      linarith)
  refine ⟨min e0 e1, lt_min he0 he1, ?_⟩
  intro s hs h5
  constructor
  · intro hd
    exact (min_le_left _ _).trans (hb0 s ⟨⟨hs, h5⟩, by simpa using hd⟩)
  · intro hd
    exact (min_le_right _ _).trans (hb1 s ⟨⟨hs, h5⟩, by
      change δ ≤ ‖s - (-4 / 3 : ℂ)‖
      simpa only [neg_div, sub_neg_eq_add] using hd⟩)

/-- All actual H parameters are allowed: endpoint proximity is an output. -/
theorem actual_schwarz_endpoint_capture (δ : ℝ) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ ∀ s : ℂ, 0 < s.im →
      (‖globalOriginalSchwarz s‖ < e → ‖s‖ < δ) ∧
      (‖globalOriginalSchwarz s - 1‖ < e → ‖s + 4 / 3‖ < δ) := by
  obtain ⟨d, hd, hb⟩ := actual_endpoints_compact_separation δ hδ
  refine ⟨min d (1 / 5), lt_min hd (by norm_num), ?_⟩
  intro s hs
  have h5 (c : ℂ) (hc : c.im = 0) (he : ‖globalOriginalSchwarz s - c‖ < 1 / 5) :
      ‖s‖ < 5 := by
    apply actual_schwarz_strip_radius hs
    have hh := (abs_le.mp (abs_im_le_norm (globalOriginalSchwarz s - c))).1
    simp only [sub_im, hc, sub_zero] at hh
    linarith
  constructor
  · intro he
    have he5 : ‖globalOriginalSchwarz s - 0‖ < 1 / 5 := by
      simpa using he.trans_le (min_le_right _ _)
    have hn := h5 0 (by simp) he5
    have hD : s ∈ originalClosedDomain := ⟨hs.le, by linarith⟩
    by_contra! hfar
    have hh := (hb s hD hn.le).1 hfar
    rw [endpointClosedSchwarz_interior hs] at hh
    exact (not_lt_of_ge hh) (he.trans_le (min_le_left _ _))
  · intro he
    have hn := h5 1 (by simp) (he.trans_le (min_le_right _ _))
    have hD : s ∈ originalClosedDomain := ⟨hs.le, by linarith⟩
    by_contra! hfar
    have hh := (hb s hD hn.le).2 hfar
    rw [endpointClosedSchwarz_interior hs] at hh
    exact (not_lt_of_ge hh) (he.trans_le (min_le_left _ _))

end WP.Analysis.PainleveEndpointInverse
