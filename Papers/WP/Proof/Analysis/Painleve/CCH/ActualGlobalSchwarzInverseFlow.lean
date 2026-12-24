import Papers.WP.Proof.Analysis.Painleve.CCH.ActualOriginalBulkPhaseNormalization

/-! The actual global Schwarz inverse constructs the real slow flow on its genuine image. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveGlobalSlowFlow
open Complex Set Filter Metric MeasureTheory
open PainleveGlobalPeriods PainleveGlobalUnivalence PainleveUnboundedSchwarz
open PainleveCardano PainleveNote9FullDomain PainleveOriginalSchwarz
open PainleveBulkAdiabatic PainleveBulkSchwarzPhase PainleveOriginalBulkQ
open PainlevePositivePrefix PainleveNativeElliptic PainleveCompactReturn
open WP.Topology.JordanDisk
open scoped _root_.Topology

abbrev schwarzImage : Set ℂ := boundedJordanDomain originalSchwarzCurve

lemma schwarzImage_isOpen : IsOpen schwarzImage := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  change w ∈ boundedJordanDomain originalSchwarzCurve at hw
  rw [← globalOriginalSchwarz_image] at hw
  obtain ⟨s, hs, rfl⟩ := hw
  have hmap := (globalOriginalSchwarz_analytic s hs).hasStrictDerivAt.map_nhds_eq
    (globalOriginalSchwarz_deriv_ne_zero hs)
  rw [← hmap]
  change globalOriginalSchwarz ⁻¹' schwarzImage ∈ 𝓝 s
  apply Filter.mem_of_superset (globalH_open.mem_nhds hs)
  intro q hq
  change globalOriginalSchwarz q ∈ boundedJordanDomain originalSchwarzCurve
  rw [← globalOriginalSchwarz_image]
  exact mem_image_of_mem _ hq

/-- Outside the real image this total extension has no asserted inverse or ODE property. -/
def schwarzInverse (w : ℂ) : ℂ := by
  classical
  exact if h : w ∈ schwarzImage then (actualGlobalSchwarzHomeomorph.symm ⟨w, h⟩ : ℂ) else 0

lemma schwarzInverse_memH {w : ℂ} (hw : w ∈ schwarzImage) :
    schwarzInverse w ∈ upperParameterDomain := by
  simp only [schwarzInverse, dite_eq_left hw]
  exact (actualGlobalSchwarzHomeomorph.symm ⟨w, hw⟩).property

lemma schwarzInverse_right {w : ℂ} (hw : w ∈ schwarzImage) :
    globalOriginalSchwarz (schwarzInverse w) = w := by
  rw [schwarzInverse, dite_eq_left hw, ← actualGlobalSchwarzHomeomorph_val]
  exact congrArg Subtype.val (actualGlobalSchwarzHomeomorph.apply_symm_apply ⟨w, hw⟩)

lemma schwarz_mem_image {s : ℂ} (hs : s ∈ upperParameterDomain) :
    globalOriginalSchwarz s ∈ schwarzImage := by
  change globalOriginalSchwarz s ∈ boundedJordanDomain originalSchwarzCurve
  rw [← globalOriginalSchwarz_image]
  exact mem_image_of_mem _ hs

lemma schwarzInverse_left {s : ℂ} (hs : s ∈ upperParameterDomain) :
    schwarzInverse (globalOriginalSchwarz s) = s := by
  apply globalOriginalSchwarz_injOn (schwarzInverse_memH (schwarz_mem_image hs)) hs
  exact schwarzInverse_right (schwarz_mem_image hs)

lemma schwarzInverse_continuousOn : ContinuousOn schwarzInverse schwarzImage := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hh := continuous_subtype_val.comp actualGlobalSchwarzHomeomorph.symm.continuous
  convert hh using 1
  funext w
  change schwarzInverse w = _
  exact dite_eq_left w.property

lemma schwarzInverse_hasDerivAt {w : ℂ} (hw : w ∈ schwarzImage) :
    HasDerivAt schwarzInverse
      (-24 * (Real.pi : ℂ) * I / (5 * globalOriginalJ (schwarzInverse w) ^ 2))⁻¹ w := by
  have hs := schwarzInverse_memH hw
  have hd := globalOriginalSchwarz_hasDerivAt hs
  have hstrict := (globalOriginalSchwarz_analytic _ hs).hasStrictDerivAt
  rw [hd.deriv] at hstrict
  apply (hstrict.of_local_left_inverse
    (schwarzInverse_continuousOn.continuousAt (schwarzImage_isOpen.mem_nhds hw))
    (by rw [← hd.deriv]; exact globalOriginalSchwarz_deriv_ne_zero hs) ?_).hasDerivAt
  filter_upwards [schwarzImage_isOpen.mem_nhds hw] with v hv
  exact schwarzInverse_right hv

/-- The unique analytic extension of the original reciprocal period used by the global flow. -/
def globalOriginalL (s : ℂ) : ℂ := 2 * deriv globalOriginalJ s

lemma globalOriginalL_eq_local {s : ℂ} (hs : s ∈ note9FullDomain) :
    globalOriginalL s = positiveNote9ReciprocalPeriod s := by
  rw [globalOriginalL, (global_pair_deriv_eq_local hs).1,
    (positivePeriod_hasDerivAt hs).deriv]
  ring

def flowProduct (s z : ℂ) : ℂ := z * globalOriginalJ s

def affineSchwarzClock (s z : ℂ) (t : ℝ) : ℂ :=
  globalOriginalSchwarz s + (48 * (Real.pi : ℂ) * I / (5 * flowProduct s z)) * (t : ℂ)

def inverseSlowS (s z : ℂ) (t : ℝ) : ℂ := schwarzInverse (affineSchwarzClock s z t)

def inverseSlowZ (s z : ℂ) (t : ℝ) : ℂ :=
  flowProduct s z / globalOriginalJ (inverseSlowS s z t)

lemma inverseSlowS_initial {s : ℂ} (hs : s ∈ upperParameterDomain) (z : ℂ) :
    inverseSlowS s z 0 = s := by
  simpa only [inverseSlowS, affineSchwarzClock, ofReal_zero, mul_zero, add_zero] using
    schwarzInverse_left hs

lemma inverseSlowZ_initial {s : ℂ} (hs : s ∈ upperParameterDomain) (z : ℂ) :
    inverseSlowZ s z 0 = z := by
  rw [inverseSlowZ, inverseSlowS_initial hs, flowProduct]
  exact mul_div_cancel_right₀ z (globalOriginalJ_ne_zero hs)

lemma inverseSlowS_memH {s z : ℂ} {t : ℝ}
    (ht : affineSchwarzClock s z t ∈ schwarzImage) :
    inverseSlowS s z t ∈ upperParameterDomain := schwarzInverse_memH ht

lemma inverseSlowS_clock {s z : ℂ} {t : ℝ}
    (ht : affineSchwarzClock s z t ∈ schwarzImage) :
    globalOriginalSchwarz (inverseSlowS s z t) = affineSchwarzClock s z t :=
  schwarzInverse_right ht

lemma inverseSlow_conserved {s z : ℂ} {t : ℝ}
    (ht : affineSchwarzClock s z t ∈ schwarzImage) :
    inverseSlowZ s z t * globalOriginalJ (inverseSlowS s z t) = flowProduct s z := by
  rw [inverseSlowZ, div_mul_cancel₀ _ (globalOriginalJ_ne_zero (inverseSlowS_memH ht))]

lemma inverseSlowZ_ne_zero {s z : ℂ} {t : ℝ} (hs : s ∈ upperParameterDomain)
    (hz : z ≠ 0) (ht : affineSchwarzClock s z t ∈ schwarzImage) :
    inverseSlowZ s z t ≠ 0 :=
  div_ne_zero (mul_ne_zero hz (globalOriginalJ_ne_zero hs))
    (globalOriginalJ_ne_zero (inverseSlowS_memH ht))

/-- Actual inverse-clock derivative in physical real slow time. -/
theorem inverseSlowS_hasDerivAt {s z : ℂ} {t : ℝ} (hs : s ∈ upperParameterDomain)
    (hz : z ≠ 0) (ht : affineSchwarzClock s z t ∈ schwarzImage) :
    HasDerivAt (inverseSlowS s z)
      (-2 * globalOriginalJ (inverseSlowS s z t) / inverseSlowZ s z t) t := by
  let ω := 48 * (Real.pi : ℂ) * I / (5 * flowProduct s z)
  have hc : HasDerivAt (fun u : ℂ => globalOriginalSchwarz s + ω * u) ω (t : ℂ) := by
    convert ((hasDerivAt_id (t : ℂ)).const_mul ω).const_add
      (globalOriginalSchwarz s) using 1
    all_goals simp
  have hi := schwarzInverse_hasDerivAt ht
  have hh := (hi.comp (t : ℂ) hc).comp_ofReal
  have hJ := globalOriginalJ_ne_zero (inverseSlowS_memH ht)
  have hq : flowProduct s z ≠ 0 := mul_ne_zero hz (globalOriginalJ_ne_zero hs)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  convert hh using 1
  · rfl
  · dsimp [inverseSlowZ, ω]
    dsimp [inverseSlowS]
    field_simp [hJ, hq, hπ, I_ne_zero]
    ring

/-- The second actual ODE equation follows from the same period, not a separately chosen flow. -/
theorem inverseSlowZ_hasDerivAt {s z : ℂ} {t : ℝ} (hs : s ∈ upperParameterDomain)
    (hz : z ≠ 0) (ht : affineSchwarzClock s z t ∈ schwarzImage) :
    HasDerivAt (inverseSlowZ s z) (globalOriginalL (inverseSlowS s z t)) t := by
  have hS := inverseSlowS_hasDerivAt hs hz ht
  have hJ := (globalOriginalJ_analytic _ (inverseSlowS_memH ht)).differentiableAt.hasDerivAt
  have hJS := hJ.scomp t hS
  have hn := globalOriginalJ_ne_zero (inverseSlowS_memH ht)
  have hq : flowProduct s z ≠ 0 := mul_ne_zero hz (globalOriginalJ_ne_zero hs)
  have hh := (hasDerivAt_const t (flowProduct s z)).div hJS hn
  convert hh using 1
  · rfl
  · dsimp [globalOriginalL, inverseSlowZ]
    field_simp [hn, hq]
    ring

end WP.Analysis.PainleveGlobalSlowFlow
