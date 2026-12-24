import Papers.WP.Proof.Geometry.ProjectiveCrossRatioFormula
import Papers.WP.Proof.Geometry.OnePointMobiusTopology
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Constructions

/-!
# The natural topology on the actual four-point projective orbit quotient

Configuration topology is induced from the product of four genuine one-point
compactifications. Orbit topology is the actual quotient topology. No topology
is transported from the previously constructed cross-ratio equivalence.
-/

noncomputable section
namespace WP.Geometry.ProjectiveQuadruple

open Matrix OnePoint Filter Set Topology
open scoped Topology

instance configurationTopology {K : Type*} [TopologicalSpace K] :
    TopologicalSpace (Configuration K) :=
  TopologicalSpace.induced (fun p : Configuration K => (p : Fin 4 → OnePoint K)) inferInstance

instance orbitQuotientTopology {K : Type*} [Field K] [DecidableEq K] [TopologicalSpace K] :
    TopologicalSpace (OrbitQuotient K) :=
  inferInstanceAs (TopologicalSpace
    (MulAction.orbitRel.Quotient (ProjGenLinGroup (Fin 2) K) (Configuration K)))

theorem continuous_eval {K : Type*} [TopologicalSpace K] (i : Fin 4) :
    Continuous (fun p : Configuration K => p i) :=
  (continuous_apply i).comp continuous_induced_dom

/-- This is exactly the subspace of injective tuples in the genuine product. -/
theorem configuration_isEmbedding {K : Type*} [TopologicalSpace K] :
    IsEmbedding (fun p : Configuration K => (p : Fin 4 → OnePoint K)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  intro p q h
  exact Function.Embedding.ext (congrFun h)

theorem configuration_range {K : Type*} :
    range (fun p : Configuration K => (p : Fin 4 → OnePoint K)) =
      {f | Function.Injective f} := by
  ext f
  constructor
  · rintro ⟨p, rfl⟩
    exact p.injective
  · intro hf
    exact ⟨⟨f, hf⟩, rfl⟩

theorem continuous_configuration_iff {K A : Type*} [TopologicalSpace K]
    [TopologicalSpace A] (f : A → Configuration K) :
    Continuous f ↔ ∀ i, Continuous (fun a => f a i) := by
  rw [continuous_induced_rng]
  exact continuous_pi_iff

variable {K : Type*} [NormedField K] [ProperSpace K] [DecidableEq K]

theorem continuous_pole_configuration (a : K) :
    Continuous (fun p : Configuration K =>
      ProjGenLinGroup.mk (OnePointMobiusTopology.poleMatrix a) • p) := by
  apply (continuous_configuration_iff _).mpr
  intro i
  exact (OnePointMobiusTopology.continuous_pole_action a).comp (continuous_eval i)

/-- Affine coordinate, used only in neighborhoods of finite points. -/
def affineCoordinate (x : OnePoint K) : K := x.elim 0 id

omit [ProperSpace K] [DecidableEq K] in
@[simp] theorem affineCoordinate_coe (z : K) : affineCoordinate (z : OnePoint K) = z := rfl

omit [ProperSpace K] [DecidableEq K] in
theorem coe_affineCoordinate {x : OnePoint K} (hx : x ≠ ∞) :
    ((affineCoordinate x : K) : OnePoint K) = x := by
  cases x with
  | infty => exact (hx rfl).elim
  | coe z => rfl

omit [ProperSpace K] [DecidableEq K] in
theorem continuousAt_affineCoordinate {x : OnePoint K} (hx : x ≠ ∞) :
    ContinuousAt affineCoordinate x := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx
  apply OnePoint.continuousAt_coe.mpr
  exact continuousAt_id

omit [ProperSpace K] in
theorem continuousAt_crossRatioValue_of_finite (p : Configuration K)
    (hp : ∀ i, p i ≠ ∞) : ContinuousAt crossRatioValue p := by
  let c : Configuration K → Fin 4 → K := fun q i => affineCoordinate (q i)
  have hc (i : Fin 4) : ContinuousAt (fun q => c q i) p := by
    exact (continuousAt_affineCoordinate (hp i)).comp (f := fun q : Configuration K => q i) (x := p)
      (show ContinuousAt (fun q : Configuration K => q i) p from (continuous_eval i).continuousAt)
  have hne (i j : Fin 4) (hij : i ≠ j) : c p i ≠ c p j := by
    intro h
    apply hij
    apply p.injective
    rw [← coe_affineCoordinate (hp i), ← coe_affineCoordinate (hp j)]
    exact congrArg (fun z : K => (z : OnePoint K)) h
  have hden : (c p 3 - c p 0) * (c p 2 - c p 1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hne 3 0 (by decide)))
      (sub_ne_zero.mpr (hne 2 1 (by decide)))
  have hf : ContinuousAt (fun q =>
      ((c q 3 - c q 1) * (c q 2 - c q 0)) / ((c q 3 - c q 0) * (c q 2 - c q 1))) p :=
    ((hc 3 |>.sub (hc 1)).mul (hc 2 |>.sub (hc 0))).div
      ((hc 3 |>.sub (hc 0)).mul (hc 2 |>.sub (hc 1))) hden
  apply hf.congr_of_eventuallyEq
  have he (i : Fin 4) : ∀ᶠ q : Configuration K in 𝓝 p, q i ≠ ∞ :=
    ((continuous_eval i).continuousAt.eventually (eventually_ne_nhds (hp i)))
  filter_upwards [he 0, he 1, he 2, he 3] with q h0 h1 h2 h3
  exact crossRatioValue_of_finite q (c q 0) (c q 1) (c q 2) (c q 3)
    (coe_affineCoordinate h0).symm (coe_affineCoordinate h1).symm
    (coe_affineCoordinate h2).symm (coe_affineCoordinate h3).symm

omit [NormedField K] [ProperSpace K] [DecidableEq K] in
theorem exists_avoiding_pole [Infinite K] (p : Configuration K) :
    ∃ a : K, ∀ i, p i ≠ (a : OnePoint K) := by
  have hfin : (((↑) : K → OnePoint K) ⁻¹' range p).Finite :=
    (Set.finite_range p).preimage OnePoint.coe_injective.injOn
  obtain ⟨a, ha⟩ := hfin.exists_notMem
  refine ⟨a, fun i hi => ha ?_⟩
  exact ⟨i, hi⟩

theorem continuous_crossRatioValue [Infinite K] : Continuous (crossRatioValue (K := K)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨a, ha⟩ := exists_avoiding_pole p
  let g := ProjGenLinGroup.mk (OnePointMobiusTopology.poleMatrix a)
  have hfinite : ∀ i, (g • p) i ≠ ∞ := fun i =>
    OnePointMobiusTopology.pole_action_ne_infty a (p i) (ha i)
  have h := (continuousAt_crossRatioValue_of_finite (g • p) hfinite).comp
    (continuous_pole_configuration a).continuousAt
  have he (q : Configuration K) : crossRatioValue (g • q) = crossRatioValue q :=
    congrArg Subtype.val (crossRatio_smul g q)
  simpa only [Function.comp_def, he] using h

theorem continuous_crossRatio [Infinite K] : Continuous (crossRatio (K := K)) :=
  continuous_crossRatioValue.subtype_mk _

omit [ProperSpace K] [DecidableEq K] in
theorem continuous_canonical : Continuous (canonical (K := K)) := by
  apply (continuous_configuration_iff _).mpr
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact OnePoint.continuous_coe.comp continuous_subtype_val

omit [ProperSpace K] in
theorem projection_isQuotientMap : IsQuotientMap (projection (K := K)) :=
  isQuotientMap_quotient_mk'

theorem continuous_quotientCrossRatio [Infinite K] :
    Continuous (quotientCrossRatio (K := K)) :=
  projection_isQuotientMap.continuous_iff.mpr continuous_crossRatio

/-- Cross-ratio identifies the natural PGL₂ orbit quotient topology with the
ordinary subspace topology on the twice-punctured affine field. -/
def quotientHomeomorphParameter [Infinite K] : OrbitQuotient K ≃ₜ Parameter K where
  toEquiv := quotientEquivParameter
  continuous_toFun := continuous_quotientCrossRatio
  continuous_invFun := projection_isQuotientMap.continuous.comp continuous_canonical

/-- The actual complex four-point orbit space, with its natural quotient topology. -/
def complexQuotientHomeomorph : OrbitQuotient ℂ ≃ₜ {z : ℂ // z ≠ 0 ∧ z ≠ 1} :=
  quotientHomeomorphParameter


end WP.Geometry.ProjectiveQuadruple
