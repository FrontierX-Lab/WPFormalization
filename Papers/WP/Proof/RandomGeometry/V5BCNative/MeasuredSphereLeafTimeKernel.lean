import Papers.WP.Proof.Local.BallBorel.QuotientCoordinates
import Papers.WP.Proof.Local.SamplingFamily.Source
import Papers.WP.Proof.Local.AreaRootedClasses.SourceArea
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Data.Finset.Max

/-! The finite nearest-leaf-time selection in (Y.13) and its conditional
law for a root sampled from the actual full hyperbolic area. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane ENNReal unitInterval ProbabilityTheory

namespace WP.V5.Brownian

universe u v
open WP.V5.Local WP.V5.Local.Representation

private theorem exists_minimal_time_index {n : ℕ} (times : Fin (n + 1) → I) (s : I) :
    ∃ i, ∀ j, |(s : ℝ) - times i| ≤ |(s : ℝ) - times j| := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin (n + 1) => |(s : ℝ) - times i|) ⟨0, Finset.mem_univ _⟩
  exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩

private def timeMinimizers {n : ℕ} (times : Fin (n + 1) → I) (s : I) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun i => ∀ j, |(s : ℝ) - times i| ≤ |(s : ℝ) - times j|)

private theorem timeMinimizers_nonempty {n : ℕ} (times : Fin (n + 1) → I) (s : I) :
    (timeMinimizers times s).Nonempty := by
  obtain ⟨i, hi⟩ := exists_minimal_time_index times s
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-- The original closest contour visit time, with a fixed tie rule on the finite
leaf order. Both the beginning and the end of the unit contour are allowed. -/
def nearestLeafIndex {n : ℕ} (times : Fin (n + 1) → I) (s : I) : Fin (n + 1) :=
  (timeMinimizers times s).min' (timeMinimizers_nonempty times s)

theorem nearestLeafIndex_min {n : ℕ} (times : Fin (n + 1) → I) (s : I) (j : Fin (n + 1)) :
    |(s : ℝ) - times (nearestLeafIndex times s)| ≤ |(s : ℝ) - times j| :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (timeMinimizers_nonempty times s))).2 j

private theorem nearestLeafIndex_eq_iff {n : ℕ} (times : Fin (n + 1) → I) (s : I) (i : Fin (n + 1)) :
    nearestLeafIndex times s = i ↔
      (∀ j, |(s : ℝ) - times i| ≤ |(s : ℝ) - times j|) ∧
      (∀ j : Fin (n + 1), j < i → |(s : ℝ) - times i| < |(s : ℝ) - times j|) := by
  constructor
  · intro h
    subst i
    refine ⟨nearestLeafIndex_min times s, fun j hj => ?_⟩
    by_contra! hle
    have hm : j ∈ timeMinimizers times s := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun k => hle.trans (nearestLeafIndex_min times s k)⟩
    exact (not_lt_of_ge (Finset.min'_le _ _ hm)) hj
  · rintro ⟨hMin, hTie⟩
    refine le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMin⟩)) ?_
    by_contra! hj
    exact (hTie _ hj).not_ge (nearestLeafIndex_min times s i)

theorem measurable_nearestLeafIndex {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (times : Ω → Fin (n + 1) → I) (s : Ω → I)
    (hTimes : ∀ i, Measurable (fun ω => times ω i)) (hs : Measurable s) :
    Measurable (fun ω => nearestLeafIndex (times ω) (s ω)) := by
  have hDist (i : Fin (n + 1)) : Measurable (fun ω => |(s ω : ℝ) - times ω i|) :=
    ((measurable_subtype_coe.comp hs).sub (measurable_subtype_coe.comp (hTimes i))).abs
  apply measurable_to_countable'
  intro i
  have hSet : {ω | nearestLeafIndex (times ω) (s ω) = i} =
      (⋂ j, {ω | |(s ω : ℝ) - times ω i| ≤ |(s ω : ℝ) - times ω j|}) ∩
      ⋂ (j : Fin (n + 1)) (_ : j < i),
        {ω | |(s ω : ℝ) - times ω i| < |(s ω : ℝ) - times ω j|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, nearestLeafIndex_eq_iff]
  change MeasurableSet {ω | nearestLeafIndex (times ω) (s ω) = i}
  rw [hSet]
  exact (MeasurableSet.iInter fun j => measurableSet_le (hDist i) (hDist j)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_lt (hDist i) (hDist j))

/-- Actual closest leaf visit time as a function of the source and the original
pre-rounding contour time. -/
def nearestLeafTime {n : ℕ} (times : Fin (n + 1) → I) (s : I) : I :=
  times (nearestLeafIndex times s)

/-- Rounding twice preserves the exact chosen index, even when
different original labels have tied time coordinates. -/
theorem nearestLeafIndex_nearestLeafTime {n : ℕ} (times : Fin (n+1) → I) (s : I) :
    nearestLeafIndex times (nearestLeafTime times s) = nearestLeafIndex times s := by
  let j := nearestLeafIndex times s
  have hTie := ((nearestLeafIndex_eq_iff times s j).mp rfl).2
  apply (nearestLeafIndex_eq_iff times (nearestLeafTime times s) j).mpr
  change (∀ i, |(times j:ℝ)-times j| ≤ |(times j:ℝ)-times i|) ∧
    (∀ i : Fin (n+1), i < j → |(times j:ℝ)-times j| < |(times j:ℝ)-times i|)
  simp only [sub_self,abs_zero]
  refine ⟨fun i => abs_nonneg _,fun i hi => abs_pos.mpr (sub_ne_zero.mpr ?_)⟩
  intro he
  have h := hTie i hi
  rw [he] at h
  exact (lt_irrefl _) h

theorem measurable_nearestLeafTime {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (times : Ω → Fin (n + 1) → I) (s : Ω → I)
    (hTimes : ∀ i, Measurable (fun ω => times ω i)) (hs : Measurable s) :
    Measurable (fun ω => nearestLeafTime (times ω) (s ω)) := by
  have hEval : Measurable (fun p : Fin (n + 1) × (Fin (n + 1) → I) => p.2 p.1) := by
    exact measurable_from_prod_countable_right (fun i => measurable_pi_apply i)
  exact hEval.comp ((measurable_nearestLeafIndex times s hTimes hs).prodMk (measurable_pi_iff.mpr hTimes))

/-- Root in the original Borel Dirichlet domain with full hyperbolic area
normalized by the quotient's actual total area. -/
def fullAreaUpstairsKernel : Kernel CofiniteSurfaceGroup ℍ where
  toFun Γ := (area Γ.val univ)⁻¹ • (volume : Measure ℍ).restrict (dirichletDomain Γ.val)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.smul_apply,smul_eq_mul]
    exact ((WP.V5.Local.SamplingFamily.measurable_areaMass.inv).comp measurable_subtype_coe).mul
      (((Measure.measurable_coe hs).comp WP.V5.Local.BallBorel.measurable_dirichletVolume).comp
        measurable_subtype_coe)

instance fullAreaUpstairsKernel_isMarkov : IsMarkovKernel fullAreaUpstairsKernel := by
  constructor
  intro Γ
  constructor
  change (area Γ.val univ)⁻¹ * (volume : Measure ℍ).restrict (dirichletDomain Γ.val) univ = 1
  rw [Measure.restrict_apply_univ, ← area_univ]
  exact ENNReal.inv_mul_cancel Γ.property.1 Γ.property.2

/-- Selecting a Borel upstairs representative does not change the original
conditional root law on the actual quotient. -/
theorem fullAreaUpstairsKernel_map_projection (Γ : CofiniteSurfaceGroup) :
    (fullAreaUpstairsKernel Γ).map (projection Γ.val) = areaRootLaw Γ.val := by
  change (((area Γ.val univ)⁻¹ • (volume : Measure ℍ).restrict (dirichletDomain Γ.val)).map
    (projection Γ.val)) = _
  rw [Measure.map_smul _ (measurable_projection Γ.val).aemeasurable]
  rfl

/-- The same physical root sample and its rounded contour time, conditional on
the measurable source coding. The root is kept upstairs so that the carriers
can vary with the WP surface. -/
def fullAreaLeafTimeKernel {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ)
    (times : Ω → Fin (n + 1) → I) (contourTime : Ω × ℍ → I) : Kernel Ω (I × ℍ) :=
  ((Kernel.id : Kernel Ω Ω) ⊗ₖ (fullAreaUpstairsKernel.comap (fun p : Ω × Ω => Γ p.1)
    (hΓ.comp measurable_fst))).map
    (fun p : Ω × ℍ => (nearestLeafTime (times p.1) (contourTime p), p.2))


theorem fullAreaLeafTimeKernel_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ)
    (times : Ω → Fin (n + 1) → I) (hTimes : ∀ i, Measurable (fun ω => times ω i))
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) (ω : Ω) :
    fullAreaLeafTimeKernel Γ hΓ times contourTime ω =
      (fullAreaUpstairsKernel (Γ ω)).map
        (fun z => (nearestLeafTime (times ω) (contourTime (ω,z)), z)) := by
  have hf : Measurable (fun p : Ω × ℍ => (nearestLeafTime (times p.1) (contourTime p), p.2)) :=
    (measurable_nearestLeafTime (times ∘ Prod.fst) contourTime
      (fun i => (hTimes i).comp measurable_fst) hContour).prodMk measurable_snd
  have hω : Measurable (Prod.mk ω : ℍ → Ω × ℍ) := measurable_const.prodMk measurable_id
  have hωf : Measurable (fun z : ℍ => (nearestLeafTime (times ω) (contourTime (ω,z)), z)) :=
    hf.comp hω
  ext s hs
  rw [fullAreaLeafTimeKernel, Kernel.map_apply' _ hf _ hs, Kernel.compProd_apply (hf hs), Kernel.id_apply,
    lintegral_dirac' ω (Kernel.measurable_kernel_prodMk_left' (hf hs) ω),
    Kernel.comap_apply _ (g := fun p : Ω × Ω => Γ p.1) (hΓ.comp measurable_fst),
    Measure.map_apply hωf hs]
  rfl

theorem fullAreaLeafTimeKernel_isMarkov {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ)
    (times : Ω → Fin (n + 1) → I) (hTimes : ∀ i, Measurable (fun ω => times ω i))
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) :
    IsMarkovKernel (fullAreaLeafTimeKernel Γ hΓ times contourTime) := by
  constructor
  intro ω
  rw [fullAreaLeafTimeKernel_apply Γ hΓ times hTimes contourTime hContour]
  have hChoice := (measurable_nearestLeafTime (fun _ : ℍ => times ω)
    (fun z => contourTime (ω,z)) (fun _ => measurable_const)
      (hContour.comp (measurable_const.prodMk measurable_id))).prodMk measurable_id
  exact (Measure.isProbabilityMeasure_map_iff hChoice.aemeasurable).mpr inferInstance

/-- The physical marginal of the joint leaf-time kernel is the untrimmed
uniform-area WP root. Its time marginal is precisely the pushforward of this
same sample through the nearest leaf readout. -/
theorem fullAreaLeafTimeKernel_marginals {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ)
    (times : Ω → Fin (n + 1) → I) (hTimes : ∀ i, Measurable (fun ω => times ω i))
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) (ω : Ω) :
    ((fullAreaLeafTimeKernel Γ hΓ times contourTime).snd ω).map (projection (Γ ω).val) =
      areaRootLaw (Γ ω).val ∧
    (fullAreaLeafTimeKernel Γ hΓ times contourTime).fst ω =
      (fullAreaUpstairsKernel (Γ ω)).map
        (fun z => nearestLeafTime (times ω) (contourTime (ω,z))) := by
  have hTime := measurable_nearestLeafTime (fun _ : ℍ => times ω)
    (fun z => contourTime (ω,z)) (fun _ => measurable_const)
    (hContour.comp (measurable_const.prodMk measurable_id))
  have hChoice : Measurable (fun z : ℍ => (nearestLeafTime (times ω) (contourTime (ω,z)), z)) :=
    hTime.prodMk measurable_id
  constructor
  · rw [Kernel.snd_apply, fullAreaLeafTimeKernel_apply Γ hΓ times hTimes contourTime hContour,
      Measure.map_map measurable_snd hChoice]
    change ((fullAreaUpstairsKernel (Γ ω)).map id).map (projection (Γ ω).val) = _
    rw [Measure.map_id, fullAreaUpstairsKernel_map_projection]
  · rw [Kernel.fst_apply, fullAreaLeafTimeKernel_apply Γ hΓ times hTimes contourTime hContour,
      Measure.map_map measurable_fst hChoice]
    rfl


open WP.V5.Local.Joint WP.External WP.External.HyperbolicPacking
open WP.V5.Local.SamplingFamily WP.V5.Local.AreaRootedClasses

set_option maxHeartbeats 2000000 in
/-- Direct identification on the original physical surface. The contour
coding may be sampled jointly with the WP surface; conditioning on the coding
still uses the full area of its own physical surface. -/
theorem fullAreaLeafTimeKernel_wp_marginal {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{0,u} P} {H : HyperbolicCurveGeometry.{0,u,v} G}
    {A : AmbientRealization H} {hcomplete : CompleteAmbient A}
    (B : SourceBundle A hcomplete) (k : ℕ) (hk : WP.Stable 0 k)
    {Ω : Type*} [MeasurableSpace Ω] (X : Ω → G.Moduli 0 k (fun _ => 0)) (hX : Measurable X)
    {n : ℕ} (times : Ω → Fin (n + 1) → I) (hTimes : ∀ i, Measurable (fun ω => times ω i))
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) (ω : Ω) :
    let Γ (w : Ω) := B.cofiniteGroup 0 k hk (X w)
    let hΓ := (measurable_sourceCofiniteGroup B 0 k hk).comp hX
    ((fullAreaLeafTimeKernel Γ hΓ times contourTime).snd ω).map (projection (Γ ω).val) =
      (originalAreaRootLaw (A := A) 0 k (X ω)).map (B.pointIsometry 0 k hk (X ω)) := by
  intro Γ hΓ
  have hRoot := (fullAreaLeafTimeKernel_marginals Γ hΓ times hTimes contourTime hContour ω).1
  have hOriginal := originalAreaRootLaw_map B 0 k hk (X ω)
  exact Eq.trans hRoot hOriginal.symm

end WP.V5.Brownian
