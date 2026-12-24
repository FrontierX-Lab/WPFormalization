import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeak

/-! Localization and finite sums of locally approximated differentials. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge

variable {x : RealModel d} {a b : RealModel d → Alt d k} {A B : RealModel d → Alt d (k + 1)}


theorem localize {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ∞}
    {f : E → Y} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ r f y) :
    ∃ g : E → Y, ContDiff ℝ r g ∧ HasCompactSupport g ∧ f =ᶠ[𝓝 x] g := by
  obtain ⟨δ,hδ,h⟩ := nhds_basis_closedBall.mem_iff.mp hf
  let ψ : ContDiffBump x := ⟨δ / 2,δ,half_pos hδ,half_lt_self hδ⟩
  refine ⟨fun y => ψ y • f y,?_,ψ.hasCompactSupport.smul_right,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport ψ
    · rw [ψ.tsupport_eq] at hy
      exact (ψ.contDiff (n := r)).contDiffAt.smul (h hy)
    apply (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    rw [hz,Pi.zero_apply,zero_smul]
  · filter_upwards [ψ.eventuallyEq_one] with z hz
    rw [hz,Pi.one_apply,one_smul]

theorem Differentials.smoothAt (ha : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ a y) :
    Differentials a (extDeriv a) x := by
  obtain ⟨f, hf, _, h⟩ := localize (r := ⊤) ha
  exact (Differentials.smooth hf).congr h (h.eventuallyEq_nhds.mono fun _ h' => h'.extDeriv_eq)

theorem Differentials.zero :
    Differentials (0 : E → Alt d k) 0 x := by
  have he : extDeriv (0 : E → Alt d k) = 0 := by
    funext y
    unfold extDeriv
    rw [fderiv_zero]
    exact map_zero (alternatizeUncurryFinCLM (n := k) ℝ E ℝ)
  rw [← he]
  exact Differentials.smooth contDiff_const

theorem Differentials.sum {ι : Type} {f : ι → E → Alt d k} {g : ι → E → Alt d (k + 1)}
    {s : Finset ι} (h : ∀ i ∈ s, Differentials (f i) (g i) x) :
    Differentials (∑ i ∈ s, f i) (∑ i ∈ s, g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Differentials.zero (k := k) (x := x))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
