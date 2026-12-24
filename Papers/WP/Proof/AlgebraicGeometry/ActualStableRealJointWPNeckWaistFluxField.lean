import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxTriangle

/-! Stokes comparison for successive changes of primitive on an open set. -/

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


variable {I J : Type} {N : ℕ}


namespace RingFlux

def Vanishing (f : Fin N → E → ℝ) : Prop :=
  (∀ k, Integrable (f k)) ∧ (∑ k, ∫ x, f k x) = 0

theorem Vanishing.sub {f g : Fin N → E → ℝ} (hf : Vanishing f) (hg : Vanishing g) :
    Vanishing (fun k x => f k x - g k x) := by
  refine ⟨fun k => (hf.1 k).sub (hg.1 k), ?_⟩
  simp only [fun k => integral_sub (hf.1 k) (hg.1 k), Finset.sum_sub_distrib, hf.2, hg.2,
    sub_zero]

variable (C : OpenSmoothChartArrows I J (RealModel d)) (M : I → Set (RealModel d))

structure TestField where
  val : I → E → ℝ
  regular : ∀ i, ∀ x ∈ M i, ContDiffAt ℝ 1 (val i) x
  change : ∀ e x, x ∈ C.overlap e → x ∈ M (C.source e) →
    val (C.source e) x = val (C.target e) (C.arrow e x)

structure AngleField where
  angle : I → E → Alt d 1
  bend : I → E → Alt d 2
  pair : ∀ i, ∀ x ∈ M i, Differentials (angle i) (bend i) x
  angle_change : CompatibleOn C M angle
  bend_change : CompatibleOn C M bend

variable {C M}

structure TestData (C : OpenSmoothChartArrows I J E) (M : I → Set E)
    (U : TracePartition C N) where
  exchange : U.Exchange U
  transport : ∀ e x, x ∈ C.overlap e →
    (x ∈ M (C.source e) ↔ C.arrow e x ∈ M (C.target e))
  open_set : ∀ i, IsOpen (M i)
  test : TestField C M
  off : ∀ i, ∀ x ∈ C.chart i, x ∉ M i → test.val i =ᶠ[𝓝 x] 0

structure ClosedField (C : OpenSmoothChartArrows I J E) (M : I → Set E) where
  val : I → E → Alt d 2
  regular : ∀ i, ∀ x ∈ M i, Differentials (val i) 0 x
  change : CompatibleOn C M val

def AngleField.add (p q : AngleField C M) : AngleField C M where
  angle := p.angle + q.angle
  bend := p.bend + q.bend
  pair i x hx := (p.pair i x hx).add (q.pair i x hx)
  angle_change := by
    intro e x hx hm
    simp only [Pi.add_apply, p.angle_change e x hx hm, q.angle_change e x hx hm]
    rfl
  bend_change := by
    intro e x hx hm
    simp only [Pi.add_apply, p.bend_change e x hx hm, q.bend_change e x hx hm]
    rfl

def ClosedField.shifted (Q : ClosedField C M) (p : AngleField C M) : ClosedField C M where
  val := Q.val + p.bend
  regular i x hx := by simpa using (Q.regular i x hx).add (p.pair i x hx).closed
  change := by
    intro e x hx hm
    simp only [Pi.add_apply, Q.change e x hx hm, p.bend_change e x hx hm]
    rfl

variable {U : TracePartition C N}

theorem TestField.chain (u : TestField C M) (ho : ∀ i, IsOpen (M i))
    (e) (x) (hx : x ∈ C.overlap e) (hm : x ∈ M (C.source e))
    (hy : C.arrow e x ∈ M (C.target e)) :
    fderiv ℝ (u.val (C.source e)) x =
      (fderiv ℝ (u.val (C.target e)) (C.arrow e x)).comp (fderiv ℝ (C.arrow e) x) := by
  have he : u.val (C.source e) =ᶠ[𝓝 x] u.val (C.target e) ∘ C.arrow e := by
    filter_upwards [(C.overlapOpen e).eventually_mem hx, (ho _).eventually_mem hm] with y h k
    exact u.change e y h k
  have hj := ((C.smooth e).contDiffAt ((C.overlapOpen e).mem_nhds hx)).differentiableAt
    (by simp)
  rw [he.fderiv_eq, fderiv_comp x ((u.regular _ _ hy).differentiableAt one_ne_zero) hj]

def mul (D : TestData C M U) (u : TestField C M) (p : AngleField C M) : AngleField C M where
  angle i x := u.val i x • p.angle i x
  bend i x := realModelOneWedge (fderiv ℝ (u.val i) x) (p.angle i x) +
    u.val i x • p.bend i x
  pair i x hx := (p.pair i x hx).smul (u.regular i x hx)
  angle_change := by
    intro e x hx hm
    dsimp only
    rw [u.change e x hx hm, p.angle_change e x hx hm]
    rfl
  bend_change := by
    intro e x hx hm
    dsimp only
    rw [u.chain D.open_set e x hx hm ((D.transport e x hx).mp hm), u.change e x hx hm,
      p.angle_change e x hx hm, p.bend_change e x hx hm]
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, realModelOneWedge_apply]
    rfl

end RingFlux

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
