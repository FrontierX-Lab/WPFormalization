import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.StarCarrier
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.MeasureKernels

/-! The original infinite-star kernel is interpreted with the SAME fixed
pi/2 spine cylinder-law source. No geometric or limiting field is added. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot StarFactor

def infiniteStarAtPort (S : ClassicalSpineSource halfType) (d : RootDecoration)
    (I : BlackPort d.1) : Measure InfiniteStarSeed :=
  ((Measure.pi (fun _ : OtherPort d.1 I => ordinaryChildLaw)).prod S.probability).map
    (fun q => ⟨d.1,(d.2,⟨I,q⟩)⟩)

theorem attachInfiniteStar_sum (S : ClassicalSpineSource halfType) (d : RootDecoration) :
    attachInfiniteStar S d = (blackPorts d.1 : ℝ≥0∞)⁻¹ •
      Measure.sum (fun I : BlackPort d.1 => infiniteStarAtPort S d I) := by
  rw [attachInfiniteStar,uniformBlackPort,
    Measure.bind_smul _ _ (measurable_of_countable _).aemeasurable]
  congr 1
  ext A hA
  rw [Measure.bind_apply hA (measurable_of_countable _).aemeasurable,
    lintegral_count,Measure.sum_apply _ hA]
  rfl

theorem measurable_infiniteStarAtPort (S : ClassicalSpineSource halfType)
    (p : PatchShape) (I : BlackPort p) :
    Measurable (fun d : Coordinates p.shape × PatchRootMark p => infiniteStarAtPort S ⟨p,d⟩ I) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hI : Measurable (fun q : OtherChildren p I × Spine (Real.pi/2) =>
      (⟨I,q⟩ : Σ J : BlackPort p, OtherChildren p J × Spine (Real.pi/2))) :=
    WP.V5.BC.measurable_sigma_inclusion I
  have hmk : Measurable (fun q : (Coordinates p.shape × PatchRootMark p) ×
      (OtherChildren p I × Spine (Real.pi/2)) => (⟨p,(q.1,⟨I,q.2⟩)⟩ : InfiniteStarSeed)) :=
    (WP.V5.BC.measurable_sigma_inclusion p).comp (measurable_fst.prodMk (hI.comp measurable_snd))
  have hm := measurable_measure_prodMk_left
    (ν := (Measure.pi (fun _ : OtherPort p I => ordinaryChildLaw)).prod S.probability) (hA.preimage hmk)
  convert hm using 1
  funext d
  change (((Measure.pi (fun _ : OtherPort p I => ordinaryChildLaw)).prod S.probability).map
    (fun q => (⟨p,(d,⟨I,q⟩)⟩ : InfiniteStarSeed))) A = _
  have hf : Measurable (fun q : OtherChildren p I × Spine (Real.pi/2) =>
      (⟨p,(d,⟨I,q⟩)⟩ : InfiniteStarSeed)) := hmk.comp (measurable_const.prodMk measurable_id)
  exact Measure.map_apply (μ := (Measure.pi (fun _ : OtherPort p I => ordinaryChildLaw)).prod S.probability) hf hA

theorem measurable_attachInfiniteStar (S : ClassicalSpineSource halfType) : Measurable (attachInfiniteStar S) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  apply Measure.measurable_of_measurable_coe
  intro A hA
  change Measurable (fun d : Coordinates p.shape × PatchRootMark p => attachInfiniteStar S ⟨p,d⟩ A)
  simp_rw [attachInfiniteStar_sum,Measure.smul_apply,Measure.sum_apply _ hA,smul_eq_mul]
  apply Measurable.const_mul
  apply Measurable.tsum
  intro I
  exact (Measure.measurable_coe hA).comp (measurable_infiniteStarAtPort S p I)

end WP.V5.Brownian.BC.CyclicReroot
