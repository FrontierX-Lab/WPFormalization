import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskArrow

/-! At a finite branch point a full derivative agrees with a single branch. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff
open ComplexEtale Pieces Forget Forget.Descent
open Collision (stable_succ)

namespace Transfer

variable {I X Y : Type} [Finite I] [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

theorem germ_dense (f : I → X → Y) (g : X → Y) (x : X)
    (hf : ∀ i, ∀ᶠ y in 𝓝 x, ContinuousAt (f i) y) (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y)
    (h : ∀ᶠ y in 𝓝 x, ∃ i, f i y = g y) :
    ∃ i, ∃ᶠ y in 𝓝 x, f i =ᶠ[𝓝 y] g := by
  classical
  let _ := Fintype.ofFinite I
  suffices aux : ∀ s : Finset I, (∀ᶠ y in 𝓝 x, ∃ i ∈ s, f i y = g y) →
      ∃ i, ∃ᶠ y in 𝓝 x, f i =ᶠ[𝓝 y] g by
    apply aux Finset.univ
    simpa using h
  intro s hs
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i,hi,_⟩ := hs.self_of_nhds
    exact (Finset.notMem_empty i hi).elim
  | @insert a s _ ih =>
    by_cases ha : ∃ᶠ y in 𝓝 x, f a =ᶠ[𝓝 y] g
    · exact ⟨a,ha⟩
    apply ih
    filter_upwards [eventually_eventually_nhds.mpr hs,not_frequently.mp ha,
      eventually_all.mpr hf,hg] with y hy hne hyf hyg
    by_contra! hn
    apply hne
    have hv : ∀ᶠ z in 𝓝 y, ∀ i : I, i ∈ s → f i z ≠ g z := by
      apply eventually_all.mpr
      intro i
      by_cases hi : i ∈ s
      · by_contra! he
        exact hn i hi (tendsto_nhds_unique_of_frequently_eq (hyf i).tendsto hyg.tendsto
          (he.mono fun z hz => hz.2))
      simp [hi]
    filter_upwards [hv,hy] with z hz h'
    obtain ⟨i,hi,he⟩ := h'
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact he
    exact (hz i hi he).elim


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem pick (f : I → E → F) (g : E → F) (x : E)
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) x) (hg : ContDiffAt ℝ ∞ g x)
    (h : ∀ᶠ y in 𝓝 x, ∃ i, f i y = g y) :
    ∃ i, f i x = g x ∧ fderiv ℝ (f i) x = fderiv ℝ g x := by
  have hc (u : E → F) (hu : ContDiffAt ℝ ∞ u x) :
      ∀ᶠ y in 𝓝 x, ContinuousAt u y :=
    ((hu.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ hh => hh.continuousAt
  obtain ⟨i,hi⟩ := germ_dense f g x (fun i => hc _ (hf i)) (hc _ hg) h
  exact ⟨i,tendsto_nhds_unique_of_frequently_eq (hf i).continuousAt.tendsto
    hg.continuousAt.tendsto (hi.mono fun _ he => he.self_of_nhds),
    tendsto_nhds_unique_of_frequently_eq ((hf i).continuousAt_fderiv (by simp)).tendsto
      (hg.continuousAt_fderiv (by simp)).tendsto (hi.mono fun _ he => he.fderiv_eq)⟩

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
