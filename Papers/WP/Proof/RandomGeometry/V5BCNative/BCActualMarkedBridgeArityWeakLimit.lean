import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityProbability
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeInteriorGrid
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Weak convergence of the original endpoint-conditioned scalar arity bridge in path space. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set WithLp
open scoped Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev InteriorTime := Ioo (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)

private def evaluate (s : Finset InteriorTime) : C(ArityPath, s → ℝ) :=
  ⟨fun x t => x (actualMarkedBridgeIncludeTime t), continuous_pi fun _ =>
    continuous_eval_const _⟩

private def restrictSamples {s t : Finset InteriorTime} (h : s ⊆ t) : C((t → ℝ), (s → ℝ)) :=
  ⟨fun x i => x ⟨i, h i.2⟩, continuous_pi fun _ => continuous_apply _⟩

private def Test : StarSubalgebra ℝ (ArityPath →ᵇ ℝ) where
  carrier := {g | ∃ s : Finset InteriorTime, ∃ f : (s → ℝ) →ᵇ ℝ, g = f.compContinuous (evaluate s)}
  add_mem' := by
    classical
    rintro g h ⟨s, f, rfl⟩ ⟨t, k, rfl⟩
    let l := s ∪ t
    let S : C((l → ℝ), (s → ℝ)) := restrictSamples Finset.subset_union_left
    let T : C((l → ℝ), (t → ℝ)) := restrictSamples Finset.subset_union_right
    refine ⟨l, f.compContinuous S + k.compContinuous T, ?_⟩
    ext x
    rfl
  mul_mem' := by
    classical
    rintro g h ⟨s, f, rfl⟩ ⟨t, k, rfl⟩
    let l := s ∪ t
    let S : C((l → ℝ), (s → ℝ)) := restrictSamples Finset.subset_union_left
    let T : C((l → ℝ), (t → ℝ)) := restrictSamples Finset.subset_union_right
    refine ⟨l, f.compContinuous S * k.compContinuous T, ?_⟩
    ext x
    rfl
  zero_mem' := ⟨∅, 0, rfl⟩
  one_mem' := ⟨∅, 1, rfl⟩
  algebraMap_mem' c := ⟨∅, BoundedContinuousFunction.const _ c, rfl⟩
  star_mem' := by
    rintro g ⟨s, f, rfl⟩
    exact ⟨s, star f, rfl⟩

private theorem dense_interiorTime : DenseRange actualMarkedBridgeIncludeTime := by
  intro x
  rw [closure_subtype]
  have h : (Subtype.val : ArityTime → ℝ) '' range actualMarkedBridgeIncludeTime =
      Ioo (0 : ℝ) 1 := by
    rw [← range_comp]
    exact Subtype.range_val
  rw [h, closure_Ioo zero_ne_one]
  exact x.2

private theorem test_separates :
    (Test.map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  classical
  intro x y hxy
  have hNe : ∃ t : InteriorTime, x (actualMarkedBridgeIncludeTime t) ≠
      y (actualMarkedBridgeIncludeTime t) := by
    by_contra! h
    apply hxy
    apply DFunLike.ext
    intro t
    have hclosed : IsClosed {t | x t = y t} := isClosed_eq x.continuous y.continuous
    exact hclosed.closure_subset_iff.2 (by rintro _ ⟨i, rfl⟩; exact h i) (dense_interiorTime t)
  obtain ⟨t, ht⟩ := hNe
  let s : Finset InteriorTime := {t}
  let i : s := ⟨t, Finset.mem_singleton_self t⟩
  let G : C((s → ℝ), ℝ) :=
    ⟨fun v => min 1 (dist (v i) (x (actualMarkedBridgeIncludeTime t))),
      continuous_const.min ((continuous_apply i).dist continuous_const)⟩
  have hG₀ (v : s → ℝ) : 0 ≤ G v := le_min zero_le_one dist_nonneg
  have hG₁ (v : s → ℝ) : G v ≤ 1 := min_le_left _ _
  let g := BoundedContinuousFunction.mkOfBound G 1 (by
    intro v w
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hG₀ v, hG₁ v, hG₀ w, hG₁ w])
  let f := g.compContinuous (evaluate s)
  have hf : f ∈ Test := ⟨s, g, rfl⟩
  let F : (ArityPath →ᵇ ℝ) →⋆ₐ[ℝ] C(ArityPath, ℝ) :=
    BoundedContinuousFunction.toContinuousMapStarₐ ℝ
  refine ⟨⇑(F f), ⟨F f, StarSubalgebra.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩, ?_⟩
  change min 1 (dist (x (actualMarkedBridgeIncludeTime t)) (x (actualMarkedBridgeIncludeTime t))) ≠
    min 1 (dist (y (actualMarkedBridgeIncludeTime t)) (x (actualMarkedBridgeIncludeTime t)))
  rw [dist_self, min_eq_right zero_le_one]
  exact (lt_min zero_lt_one (dist_pos.2 ht.symm)).ne

private theorem test_integral_tendsto (z : ℕ → ℤ × ℤ) {d : ℝ × ℝ}
    (hz : Tendsto (fun n => actualMarkedBridgeScaledEndpoint n (z n)) atTop (𝓝 d))
    (g : ArityPath →ᵇ ℝ) (hg : g ∈ Test) :
    Tendsto (fun n => ∫ x, g x ∂actualMarkedBridgeArityPathLaw n (z n)) atTop
      (𝓝 (∫ x, g x ∂(actualMarkedBridgeWienerLaw d.1 : Measure ArityPath))) := by
  obtain ⟨s, f, rfl⟩ := hg
  let i := s.orderIsoOfFin rfl
  let t : Fin s.card → InteriorTime := fun k => i k
  have ht : StrictMono t := i.strictMono
  let P : C(EuclideanSpace ℝ (Fin s.card), (s → ℝ)) :=
    ⟨fun x j => x (i.symm j),
      continuous_pi fun j => PiLp.continuous_apply 2 (fun _ : Fin s.card => ℝ) (i.symm j)⟩
  have h := actualMarkedBridgeArity_interior_grid_limit t ht z hz (f.compContinuous P)
  have hread (x : ArityPath) :
      P (actualMarkedBridgeArityEvaluation (actualMarkedBridgeIncludeTime ∘ t) x) =
        evaluate s x := by
    funext j
    change x (actualMarkedBridgeIncludeTime (i (i.symm j) : InteriorTime)) =
      x (actualMarkedBridgeIncludeTime j)
    rw [i.apply_symm_apply]
  simpa only [BoundedContinuousFunction.compContinuous_apply, hread] using h

/-- The original exact joint endpoint conditioning has the actual Wiener bridge as its scalar
arity interpolation limit in the weak topology on continuous unit-time paths. -/
theorem actualMarkedBridgeArity_weak_Wiener_limit
    (p : ProbabilityMeasure ArityPath) (z : ℕ → ℤ × ℤ) {d : ℝ × ℝ}
    (hz : Tendsto (fun n => actualMarkedBridgeScaledEndpoint n (z n)) atTop (𝓝 d)) :
    Tendsto (fun n => actualMarkedBridgeArityProbability p n (z n)) atTop
      (𝓝 (actualMarkedBridgeWienerLaw d.1)) := by
  apply ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ
    (actualMarkedBridgeArityProbability_tight p z hz) test_separates
  intro g hg
  apply (test_integral_tendsto z hz g hg).congr'
  filter_upwards [actualMarkedBridgeArityProbability_eventually_eq p z hz] with n he
  rw [he]

/-- In particular, bounded continuous tests converge under the original scalar arity laws
themselves, since the choice of inadmissible early endpoints disappears eventually. -/
theorem actualMarkedBridgeArityPath_integral_Wiener_limit
    (z : ℕ → ℤ × ℤ) {d : ℝ × ℝ}
    (hz : Tendsto (fun n => actualMarkedBridgeScaledEndpoint n (z n)) atTop (𝓝 d))
    (g : ArityPath →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, g x ∂actualMarkedBridgeArityPathLaw n (z n)) atTop
      (𝓝 (∫ x, g x ∂(actualMarkedBridgeWienerLaw d.1 : Measure ArityPath))) := by
  let p := actualMarkedBridgeWienerLaw d.1
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ |>.1
    (actualMarkedBridgeArity_weak_Wiener_limit p z hz)
  apply (h g).congr'
  filter_upwards [actualMarkedBridgeArityProbability_eventually_eq p z hz] with n he
  rw [he]

end WP.V5.Brownian.BC.OrdinaryOffspring
