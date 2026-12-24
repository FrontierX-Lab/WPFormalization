import Papers.WP.Proof.Geometry.ProjectiveClutchingCoordinates
import Papers.WP.Proof.Topology.Clutching.ComplexBoundaryGauge

/-! Actual nonzero coordinate gauges extracted from an actual base-preserving
fiberwise complex-linear bundle homeomorphism. -/
noncomputable section
namespace WP.Geometry.ComplexClutching.Necessity
open ProjectiveNodal WP.CircleLift Set Topology Bundle

def unitModel : ClutchingModel := ContinuousLinearMap.id ℂ ℂ

theorem unitModel_ne_zero : unitModel ≠ 0 := by
  intro h
  have h' := congrArg (fun L : ClutchingModel => L 1) h
  norm_num [unitModel] at h'

theorem patch_mem (i : Bool) (z : ℂ) : pointPatch i z ∈ (lineChart i).source := by
  rw [lineChart_source]
  exact ⟨z,rfl⟩

variable (f g : C(Circle,ℂ)) (hf : ∀ z,f z ≠ 0) (hg : ∀ z,g z ≠ 0)

def frame (i : Bool) (b : PLine) (hb : b ∈ (lineChart i).source) : ClutchingFiber f hf b :=
  (clutchingCoordinate f hf i b hb).symm unitModel

def planeFrame (i : Bool) (z : ℂ) : ClutchingTotal f hf :=
  ⟨pointPatch i z,frame f hf i (pointPatch i z) (patch_mem i z)⟩

theorem planeFrame_continuous (i : Bool) : Continuous (planeFrame f hf i) := by
  have h := (clutchingTrivialization f hf i).continuousOn_symm.comp_continuous
    ((pointPatch_isOpenEmbedding i).continuous.prodMk continuous_const)
    (fun z => ⟨patch_mem i z,Set.mem_univ unitModel⟩)
  exact h

variable (Φ : ∀ b,ClutchingFiber f hf b ≃L[ℂ] ClutchingFiber g hg b)

def gaugeAt (i : Bool) (b : PLine) (hb : b ∈ (lineChart i).source) : ℂ :=
  clutchingCoordinate g hg i b hb (Φ b (frame f hf i b hb)) 1

theorem gaugeAt_nonzero (i : Bool) (b : PLine) (hb : b ∈ (lineChart i).source) :
    gaugeAt f g hf hg Φ i b hb ≠ 0 := by
  have hframe : frame f hf i b hb ≠ 0 := by
    intro h
    exact unitModel_ne_zero ((clutchingCoordinate f hf i b hb).symm.map_eq_zero_iff.mp h)
  have hφ : Φ b (frame f hf i b hb) ≠ 0 := by
    intro h
    exact hframe ((Φ b).map_eq_zero_iff.mp h)
  have hcoord : clutchingCoordinate g hg i b hb (Φ b (frame f hf i b hb)) ≠ 0 := by
    intro h
    exact hφ ((clutchingCoordinate g hg i b hb).map_eq_zero_iff.mp h)
  intro h
  apply hcoord
  apply ContinuousLinearMap.ext_ring
  exact h

theorem gaugeAt_explicit (i : Bool) (b : PLine) (hb : b ∈ (lineChart i).source) :
    gaugeAt f g hf hg Φ i b hb =
      coordScalar (radialClutchingScalar g) (clutchingIndex b) i b *
        coordScalar (radialClutchingScalar f) i (clutchingIndex b) b * (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ) (Φ b unitModel)) := by
  unfold gaugeAt frame
  rw [clutchingCoordinate_apply,clutchingCoordinate_symm]
  let Ψ : ClutchingModel ≃L[ℂ] ClutchingModel := Φ b
  let a : ℂ := coordScalar (radialClutchingScalar g) (clutchingIndex b) i b
  let c : ℂ := coordScalar (radialClutchingScalar f) i (clutchingIndex b) b
  change (a • Ψ (c • unitModel)) 1 = a * c * Ψ unitModel 1
  rw [Ψ.map_smul]
  simp only [_root_.smul_apply,smul_eq_mul]
  ring

/-- This equality is forced by the actual fiber linear map and the original two
transition functions, rather than supplied as a gluing assumption. -/
theorem gaugeAt_cross (b : PLine) (hb : b ∈ projectiveClutchingOverlap) :
    gaugeAt f g hf hg Φ false b hb.1 * radialClutchingScalar f b =
      gaugeAt f g hf hg Φ true b hb.2 * radialClutchingScalar g b := by
  rw [gaugeAt_explicit,gaugeAt_explicit]
  have hfn := radialClutchingScalar_ne_zero f hf b hb
  have hgn := radialClutchingScalar_ne_zero g hg b hb
  cases clutchingIndex b <;>
    simp only [coordScalar,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,
      one_mul,mul_one]
  all_goals field_simp [hfn,hgn]

variable (e : ClutchingTotal f hf ≃ₜ ClutchingTotal g hg)
  (he : ∀ (b : PLine) (v : ClutchingFiber f hf b),e ⟨b,v⟩ = ⟨b,Φ b v⟩)

include e he in
theorem gaugePlane_continuous (i : Bool) : Continuous
    (fun z => gaugeAt f g hf hg Φ i (pointPatch i z) (patch_mem i z)) := by
  have hframe := e.continuous.comp (planeFrame_continuous f hf i)
  have hcoord := (clutchingTrivialization g hg i).continuousOn.comp_continuous hframe (by
    intro z
    change e ⟨pointPatch i z,frame f hf i (pointPatch i z) (patch_mem i z)⟩ ∈ _
    rw [he]
    exact patch_mem i z)
  have h := hcoord.snd.clm_apply (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))
  convert h using 1
  funext z
  change _ = (clutchingTrivialization g hg i
    (e ⟨pointPatch i z,frame f hf i (pointPatch i z) (patch_mem i z)⟩)).2 1
  rw [he]
  rfl

def planeGauge (i : Bool) : C(ℂ,ℂ) :=
  ⟨fun z => gaugeAt f g hf hg Φ i (pointPatch i z) (patch_mem i z),
    gaugePlane_continuous f g hf hg Φ e he i⟩

theorem planeGauge_nonzero (i : Bool) (z : ℂ) : planeGauge f g hf hg Φ e he i z ≠ 0 :=
  gaugeAt_nonzero f g hf hg Φ i (pointPatch i z) (patch_mem i z)

end WP.Geometry.ComplexClutching.Necessity
