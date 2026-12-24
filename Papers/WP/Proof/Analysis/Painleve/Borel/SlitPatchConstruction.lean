import Papers.WP.Proof.Analysis.Painleve.Borel.SlitPathGeometry
import Papers.WP.Proof.Analysis.Painleve.Borel.VolterraAnalyticFixedPoint
import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelEquation

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric
open WP.External.PainleveAnalytic

lemma exists_slit_native_patch {p : ℂ} (hp : p∈borelSlit) :
    ∃ K : Set ℂ, ∃ f : ℂ→ℂ, IsCompact K ∧ Convex ℝ K ∧
      (0:ℂ)∈interior K ∧ p∈interior K ∧ K⊆borelSlit ∧
      ContinuousOn f K ∧ AnalyticOnNhd ℂ f (interior K) ∧
      ∀ z∈K, f z=nativeVolterraRhs f z := by
  obtain ⟨K,hK,hcv,h0,hpK,hsub⟩ := exists_compact_convex_path_neighborhood hp
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨f,hf,hfa,he⟩ := exists_analytic_nativeVolterra_solution hcv h0
    (fun z => slit_denominator_ne_zero (hsub z.property))
  exact ⟨K,f,hK,hcv,h0,hpK,hsub,hf,hfa,he⟩

def slitPatchSet (p : borelSlit) : Set ℂ :=
  Classical.choose (exists_slit_native_patch p.property)

def slitPatchFunction (p : borelSlit) : ℂ→ℂ :=
  Classical.choose (Classical.choose_spec (exists_slit_native_patch p.property))

lemma slitPatch_spec (p : borelSlit) : IsCompact (slitPatchSet p) ∧ Convex ℝ (slitPatchSet p) ∧
    (0:ℂ)∈interior (slitPatchSet p) ∧ (p:ℂ)∈interior (slitPatchSet p) ∧
    slitPatchSet p⊆borelSlit ∧ ContinuousOn (slitPatchFunction p) (slitPatchSet p) ∧
    AnalyticOnNhd ℂ (slitPatchFunction p) (interior (slitPatchSet p)) ∧
    ∀ z∈slitPatchSet p, slitPatchFunction p z=nativeVolterraRhs (slitPatchFunction p) z :=
  Classical.choose_spec (Classical.choose_spec (exists_slit_native_patch p.property))

lemma unit_ball_subset_borelSlit : ball (0:ℂ) 1⊆borelSlit := by
  intro p hp
  right
  exact p.abs_re_le_norm.trans_lt (by simpa using hp)

lemma H_nativeVolterra_equation {p : ℂ} (hp : ‖p‖<1) : H p=nativeVolterraRhs H p := by
  have hd := slit_denominator_ne_zero (unit_ball_subset_borelSlit (by simpa using hp))
  have hbe := H_borel_equation hp
  unfold weightedPrimitive at hbe
  have he : (196/1875:ℂ)*p^3+p^2*(∫ t : ℝ in (0)..1, (t:ℂ)*H ((t:ℂ)*p))+
      (1/2:ℂ)*segmentConvolution H H p = (p^2-1)*H p := by
    linear_combination -hbe
  unfold nativeVolterraRhs
  rw [he, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

end WP.Analysis.PainleveBorel
