import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLimitGeodesics
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLimitScalar
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourProjectionInward

/-! The scalar law is exactly the reverse inequality at one independent
volume mark for any joint subsequential limit of the original uniform trees. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory WP.V5.Brownian.TangentCoding WP.V5.Brownian.BC
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

private abbrev Path := C(I, ℝ)
private abbrev Pair := Path × Path
private abbrev RealPair := C(ℝ, ℝ) × C(ℝ, ℝ)
private abbrev Triple := Pair × C(I × I, ℝ)

def projectedRoot (p : Triple × I) : ℝ :=
  dist (projection p.1 0) (projection p.1 p.2)

private def readCode (p : Pair × I) : ℝ :=
  originalZeroRootDistance ((extend p.1.1, extend p.1.2), p.2)

private theorem measurable_readCode : Measurable readCode := by
  have h := measurable_extendDurationPath (zero_le_one : (0 : ℝ) ≤ 1)
  exact measurable_originalZeroRootDistance.comp
    (((h.comp measurable_fst.fst).prodMk (h.comp measurable_fst.snd)).prodMk measurable_snd)

theorem measurable_projectedRoot : Measurable projectedRoot := by
  change Measurable (readCode ∘ Prod.map (Prod.fst : Triple → Pair) (@id I))
  exact measurable_readCode.comp (measurable_fst.prodMap measurable_id)

private theorem extend_eq (x : C(ℝ, ℝ)) :
    EqOn (extend (originalNormalizedRadialUnitPath x)) x (Icc 0 1) := by
  intro s hs
  change x (projIcc 0 1 zero_le_one s) = x s
  rw [coe_projIcc, min_eq_right hs.2, max_eq_right hs.1]

private theorem readCode_eq (p : RealPair × I) :
    readCode (unitSnakePair p.1, p.2) = originalZeroRootDistance p := by
  let e := p.1.1
  let z := p.1.2
  let E := extend (originalNormalizedRadialUnitPath e)
  let Z := extend (originalNormalizedRadialUnitPath z)
  have ht : finiteTreeSame 1 E = finiteTreeSame 1 e := by
    funext s t
    have hc : EqOn E e (uIcc (s : ℝ) t) :=
      (extend_eq e).mono (uIcc_subset_Icc s.property t.property)
    change (E s + E t - 2 * sInf (E '' uIcc (s : ℝ) t) = 0) =
      (e s + e t - 2 * sInf (e '' uIcc (s : ℝ) t) = 0)
    rw [hc.image_eq, hc left_mem_uIcc, hc right_mem_uIcc]
  have hz : finiteCost 1 Z = finiteCost 1 z := by
    funext s t
    exact congrArg ENNReal.ofReal (circleLabelCost_eqOn_unit (extend_eq z) s t)
  change (chainEDistance (finiteTreeSame 1 E) (finiteCost 1 Z) 0 p.2).toReal =
    (chainEDistance (finiteTreeSame 1 e) (finiteCost 1 z) 0 p.2).toReal
  rw [ht, hz]

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}

theorem projectedRoot_law (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    (μ.prod unitTimeLaw).map projectedRoot = unitZeroRootLaw := by
  have hA : μ.toMeasure.map Prod.fst = normalizedFiniteSnakeLaw.toMeasure.map unitSnakePair :=
    congrArg ProbabilityMeasure.toMeasure (triple_limit_pair hφ hμ)
  let M := (volume : Measure I)
  have h₁ : (μ.toMeasure.prod M).map (Prod.map Prod.fst id) =
      (normalizedFiniteSnakeLaw.toMeasure.prod M).map (Prod.map unitSnakePair id) := by
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id,
      ← Measure.map_prod_map _ _ continuous_unitSnakePair.measurable measurable_id, hA]
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.toMeasure.prod M).map (readCode ∘ Prod.map Prod.fst id) =
    (normalizedFiniteSnakeLaw.toMeasure.prod M).map originalZeroRootDistance
  rw [← Measure.map_map measurable_readCode (measurable_fst.prodMap measurable_id),
    h₁, Measure.map_map measurable_readCode (continuous_unitSnakePair.measurable.prodMap
      measurable_id)]
  exact congrArg (Measure.map · _) (funext readCode_eq)

theorem ae_root_le_projected (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    readRoot ≤ᵐ[(μ.prod unitTimeLaw).toMeasure] projectedRoot := by
  have h : ∀ᵐ p ∂μ.toMeasure, ∀ s t : I, p.2 (s, t) ≤ dist (projection p s) (projection p t) :=
    (ae_triple_geometry hφ hμ).mono fun _ hp => hp.2.1
  have hp : MeasurePreserving Prod.fst (μ.prod unitTimeLaw).toMeasure μ.toMeasure :=
    measurePreserving_fst
  filter_upwards [hp.quasiMeasurePreserving.ae h] with p hp'
  exact hp' 0 p.2

private theorem ordered_eq {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (f g : A → ℝ) (hf : Measurable f) (hg : Measurable g) (h : f ≤ᵐ[ν] g)
    (he : ν.map f = ν.map g) : f =ᵐ[ν] g := by
  have hi (k : A → ℝ) (hk : Measurable k) : Integrable (fun x => Real.arctan (k x)) ν := by
    apply Integrable.of_bound (Real.continuous_arctan.measurable.comp hk).aestronglyMeasurable
      (Real.pi / 2)
    exact ae_of_all _ fun a => abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,
      (Real.arctan_lt_pi_div_two _).le⟩
  let F (x : A) := Real.arctan (g x) - Real.arctan (f x)
  have hF : 0 ≤ᵐ[ν] F := h.mono fun _ h => sub_nonneg.mpr (Real.arctan_mono h)
  have hZero : ∫ x, F x ∂ν = 0 := by
    unfold F
    rw [integral_sub (hi _ hg) (hi _ hf),
      ← integral_map hg.aemeasurable Real.continuous_arctan.measurable.aestronglyMeasurable,
      ← integral_map hf.aemeasurable Real.continuous_arctan.measurable.aestronglyMeasurable,
      he, sub_self]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hF ((hi _ hg).sub (hi _ hf))).mp hZero]
    with a ha
  exact Real.arctan_injective (sub_eq_zero.mp ha).symm

/-- A single order comparison for the actual original quotient suffices.
Conversely its scalar identity forces equality in this very coupling. -/
theorem published_minimum_iff_projected_le (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    PublishedBrownianMinimumDistanceLaw ↔
      projectedRoot ≤ᵐ[(μ.prod unitTimeLaw).toMeasure] readRoot := by
  have h := ae_root_le_projected hφ hμ
  rw [published_minimum_iff_unit_laws, ← triple_limit_scalar hφ hμ, ← projectedRoot_law hφ hμ,
    ← ProbabilityMeasure.toMeasure_injective.eq_iff]
  simp only [ProbabilityMeasure.toMeasure_map]
  constructor
  · intro he
    exact (ordered_eq _ _ _ continuous_readRoot.measurable measurable_projectedRoot h he).ge
  intro h'
  exact Measure.map_congr ((h.and h').mono (fun _ hh => le_antisymm hh.1 hh.2))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
