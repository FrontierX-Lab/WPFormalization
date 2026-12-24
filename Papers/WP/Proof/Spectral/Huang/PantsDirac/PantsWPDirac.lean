import Papers.WP.Proof.Spectral.Huang.PantsDirac.PantsSourcePoint
import Papers.WP.Proof.Spectral.Huang.NativeQuadraticWaist.NativePantsVolume

/-! Exact Dirac identity for the SAME actual original WP measure. The ENNReal
mass is proved to be1 before any real integral is simplified. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory
namespace WP.V5.Spectral.PantsDiracProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking

lemma measure_eq_dirac_of_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (μ : Measure α) (p : α) (hμ : μ univ=1) : μ=Measure.dirac p := by
  ext E hE
  by_cases hp : p∈E
  · have he : E=univ := Set.eq_univ_of_forall (fun x=>by simpa only [Subsingleton.elim x p] using hp)
    rw [he, hμ, Measure.dirac_apply_of_mem (Set.mem_univ p)]
  · have he : E=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hp (by simpa only [Subsingleton.elim x p] using hx)
    simp only [he, measure_empty]

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc}
  {hs : WP.Stable 0 3} {S : ClassicalWPTypeSource B0 0 3 hs}

/-- The exact ENNReal mass, including the exclusion of infinite mass. -/
lemma pants_wp_mass (L : Fin 3→ℝ) (hL : ∀ i, 0 ≤ L i) :
    G.wpMeasure 0 3 L univ=1 := by
  apply (ENNReal.toReal_eq_one_iff _).mp
  exact NativeQuadraticWaistProof.actual_pants_volume G L hL

/-- Full actual measure equality, retaining all three external lengths and labels. -/
theorem pants_wp_dirac (D : ClassicalBorderedTypeSource S)
    (L : Fin 3→ℝ) (hL : ∀ i, 0 ≤ L i) :
    G.wpMeasure 0 3 L=Measure.dirac (pantsPoint D L hL) := by
  let _ := pants_original_subsingleton D L hL
  exact measure_eq_dirac_of_subsingleton _ _ (pants_wp_mass L hL)

/-- Every real function on this actual single point is genuinely integrable.
This is not inferred from the convention that a nonintegrable Bochner integral is0. -/
theorem pants_integrable (D : ClassicalBorderedTypeSource S)
    (L : Fin 3→ℝ) (hL : ∀ i, 0 ≤ L i) (f : G.Moduli 0 3 L→ℝ) :
    Integrable f (G.wpMeasure 0 3 L) := by
  have hf : f=(fun _=>f (pantsPoint D L hL)) := by
    funext X
    rw [eq_pantsPoint D L hL X]
  rw [hf]
  let _ : IsFiniteMeasure (G.wpMeasure 0 3 L) :=
    ⟨by rw [pants_wp_mass L hL]; exact ENNReal.one_lt_top⟩
  exact integrable_const _

theorem pants_integral (D : ClassicalBorderedTypeSource S)
    (L : Fin 3→ℝ) (hL : ∀ i, 0 ≤ L i) (f : G.Moduli 0 3 L→ℝ) :
    (∫ X, f X ∂G.wpMeasure 0 3 L)=f (pantsPoint D L hL) := by
  have hf : f=(fun _=>f (pantsPoint D L hL)) := by
    funext X
    rw [eq_pantsPoint D L hL X]
  rw [hf, integral_const]
  simp only [measureReal_def, pants_wp_mass L hL, ENNReal.toReal_one, one_smul]

end WP.V5.Spectral.PantsDiracProof
