import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFourthPoint

/-! The fourth marking gives a local biholomorphic parameter on the original chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.Cohomology Physical Pieces
namespace Sphere

open SmoothCurves
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "C₄" => StableMarkedCurveFamily G₀ 0 4
local notation "V" => Model (WP.dimension 0 4)
variable (C : C₄) [Smooth C.prestable.projection]
    (D : C₄) [Smooth D.prestable.projection]
    (i : Index (families h₄))
local notation "Y" q:max => Pieces.curve (domains h₄) i q

theorem inverse_chart (x : V) (hx : x ∈ valid h₄ i)
    [Smooth (Y x).prestable.projection] {a : ℂ}
    (ha : marked h₄ (3 : Fin 4) = loc h₄ (Y x) false a) :
    ∃ y : ℂ → V, AnalyticAt ℂ y a ∧ ∀ᶠ w in 𝓝 a,
      ∃ (_ : Smooth (Y (y w)).prestable.projection) (_ : y w ∈ valid h₄ i),
        marked h₄ (3 : Fin 4) = loc h₄ (Y (y w)) false w := by
  have hu : Subsingleton (Y x ⟶ Y x) := by
    let _ := genusZero_pointed_subsingleton h₄ (C := Y x) (C' := Y x)
    exact (genusZero_pointedEquiv h₄).injective.subsingleton
  obtain ⟨U, hU, hh⟩ := diagonal_near (comparisons h₄) (i := i) (valid_sub h₄ i hx) hu
  obtain ⟨f, hf, he⟩ := fourth_affine i hx
  let T : V ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let g := f ∘ T.symm
  have hg : AnalyticAt ℂ g (T x) :=
    hf.comp_of_eq (T.symm.analyticAt _) (T.symm_apply_apply x)
  have hz : g (T x) = a := by
    rw [show g = f ∘ T.symm from rfl, Function.comp_apply, T.symm_apply_apply]
    exact loc_injective h₄ (Y x) false (he.self_of_nhds.choose_spec.symm.trans ha)
  have ht : Tendsto T.symm (𝓝 (T x)) (𝓝 x) := by
    simpa using T.symm.continuous.tendsto (T x)
  have hp := ht.eventually ((Eventually.and hU he).and ((valid_open h₄ i).eventually_mem hx))
  have hn : deriv g (T x) ≠ 0 := by
    apply Uniformization.deriv_ne_zero_of_injOn hg hp
    intro v hv w hw hvw
    obtain ⟨hs, hs'⟩ := hv.1.2
    obtain ⟨ht, ht'⟩ := hw.1.2
    change f (T.symm v) = f (T.symm w) at hvw
    rw [hvw] at hs'
    exact T.symm.injective (hh _ hv.1.1 _ hw.1.1 (same_fourth _ _ hs' ht'))
  let l := HasStrictDerivAt.localInverse g (deriv g (T x)) (T x) hg.hasStrictDerivAt hn
  have hl : AnalyticAt ℂ l (g (T x)) := hg.analyticAt_localInverse hn
  have hl₀ : l (g (T x)) = T x :=
    (hg.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
  have hl' : ∀ᶠ w in 𝓝 (g (T x)), g (l w) = w := hg.hasStrictDerivAt.eventually_right_inverse hn
  rw [← hz]
  refine ⟨T.symm ∘ l, (T.symm.analyticAt _).comp hl, ?_⟩
  have hl'' := hl.continuousAt.tendsto
  rw [hl₀] at hl''
  filter_upwards [hl''.eventually hp, hl'] with w hw hw'
  obtain ⟨hs, he'⟩ := hw.1.2
  refine ⟨hs, hw.2, ?_⟩
  exact he'.trans (congrArg (loc h₄ _ false) hw')

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
