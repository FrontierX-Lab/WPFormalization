import Papers.WP.Proof.RandomGeometry.V5BCNative.StarRerootLaw.StarKernels
import Papers.WP.Proof.RandomGeometry.V5BCNative.CellMeasurable.Support
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.FullSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryRawAdapter.RawPath

/-! Exact elementary support conditions for the original full q-infinite
seed; no geometric selection, source identity or wanted law is a field. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.QInfiniteRealization
open Common VertexRoot CyclicReroot SourceConstruction StationaryLabelL2
open WP.V5.Brownian.BC.Geometry

def SeedSupport (d : InfiniteStarSeed) : Prop :=
  BlobPatchCell d.1 d.2.1.1 ∧
    (∀ j : OtherPort d.1 d.2.2.1,StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2) ∧
    ∀ M : ℝ,∃ k : ℕ,trajectoryLabel d.2.2.2.2.val k<M

lemma escape_iff_nat (w : Spine (Real.pi/2)) :
    (∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M) ↔
      ∀ n : ℕ,∃ k : ℕ,trajectoryLabel w.val k < -(n : ℝ) := by
  constructor
  · exact fun h n => h (-(n : ℝ))
  · intro h M
    obtain ⟨n,hn⟩ := exists_nat_gt (-M)
    obtain ⟨k,hk⟩ := h n
    exact ⟨k,by linarith⟩

lemma measurable_spineLabel (k : ℕ) :
    Measurable (fun w : Spine (Real.pi/2) => trajectoryLabel w.val k) := by
  unfold trajectoryLabel
  exact Finset.measurable_sum _ fun i _ =>
    measurable_actual_step_increment.comp ((measurable_pi_apply i).comp measurable_subtype_coe)

lemma measurableSet_spineEscape :
    MeasurableSet {w : Spine (Real.pi/2) | ∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M} := by
  simp_rw [escape_iff_nat]
  simpa only [Set.ofPred_forall,Set.ofPred_exists] using
    MeasurableSet.iInter (fun (n : ℕ) => MeasurableSet.iUnion fun (k : ℕ) =>
      measurableSet_lt (measurable_spineLabel k) (measurable_const (a := -(n : ℝ))))

lemma measurableSet_seedSupport : MeasurableSet {d | SeedSupport d} := by
  apply measurableSet_setOfPred.mpr
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  have ho : Measurable (fun z : Σ I : BlackPort p,OtherChildren p I × Spine (Real.pi/2) =>
      ∀ j : OtherPort p z.1,StrictAdmissible (Real.pi/2) (z.2.1 j).1 (z.2.1 j).2) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro I
    change Measurable (fun z : OtherChildren p I × Spine (Real.pi/2) =>
      ∀ j : OtherPort p I,StrictAdmissible (Real.pi/2) (z.1 j).1 (z.1 j).2)
    apply Measurable.forall
    intro j
    exact (measurableSet_finiteStrict (Real.pi/2)).mem.comp
      ((measurable_pi_apply j).comp measurable_fst)
  have he : Measurable (fun z : Σ I : BlackPort p,OtherChildren p I × Spine (Real.pi/2) =>
      ∀ M : ℝ,∃ k : ℕ,trajectoryLabel z.2.2.val k<M) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro I
    exact measurableSet_spineEscape.mem.comp measurable_snd
  exact (((measurableSet_blobPatchCell p).mem.comp measurable_fst.fst).and
    ((ho.and he).comp measurable_snd))

lemma sizeBiasedRootQ_ae_blobCell :
    ∀ᵐ d : RootDecoration ∂sizeBiasedRootQ,BlobPatchCell d.1 d.2.1 := by
  unfold sizeBiasedRootQ
  exact Measure.ae_smul_measure
    ((withDensity_absolutelyContinuous _ _).ae_le rootDecorationQ_ae_blobCell) _

lemma ordinaryChildLaw_ae_strict :
    ∀ᵐ t ∂ordinaryChildLaw,StrictAdmissible (Real.pi/2) t.1 t.2 :=
  criticalTreeMeasure_ae_strict (Real.pi/2)

/-- The elementary measurable-event direction of Giry bind; it does not
assert a measurable geometric realization or conditional area-root law. -/
lemma ae_bind_of_measurable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (mu : Measure A) (f : A → Measure X) (hf : AEMeasurable f mu)
    (P : X → Prop) (hP : MeasurableSet {x | P x})
    (h : ∀ᵐ a ∂mu,∀ᵐ x ∂f a,P x) : ∀ᵐ x ∂mu.bind f,P x := by
  rw [ae_iff]
  change (mu.bind f) {x | P x}ᶜ=0
  rw [Measure.bind_apply hP.compl hf]
  calc
    _ = ∫⁻ _ : A,(0 : ℝ≥0∞) ∂mu := lintegral_congr_ae
      (h.mono fun a ha => by simpa only [ae_iff,Set.compl_ofPred] using ha)
    _ = 0 := by simp

end WP.V5.Brownian.BC.QInfiniteRealization
