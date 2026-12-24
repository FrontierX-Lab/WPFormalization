import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxTilt
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSegmentBridge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxMoment

/-! Split the flux across a physical level into its two oriented endpoint terms. -/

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



open RingFlux

variable {I J : Type} {N : ℕ}
variable {C : OpenSmoothChartArrows I J (RealModel d)} {M : I → Set (RealModel d)}
variable {U : TracePartition C N} (D : TestData C M U)

def cornerField (Q : ClosedField C M) (p q : AngleField C M) (m : TestField C M)
    (a : ℝ) (l : Fin N) (x : E) :=
  let i := U.chart l
  U.weight l x * cornerError (Q.val i x) (p.bend i x) (q.bend i x)
    (p.angle i x) (q.angle i x) (fderiv ℝ (m.val i) x)
    (fderiv ℝ (D.test.val i) x) (a - m.val i x)

theorem corner_zero (Q T B : Alt d 2) (θ β : Alt d 1) (ζ : E →L[ℝ] ℝ) (v : ℝ) :
    cornerError Q T B θ β ζ 0 v = 0 := by
  simp only [cornerError,triangle,flux_zero,sub_zero]

theorem corner_vanish (Q : ClosedField C M) (p q : AngleField C M) (m : TestField C M)
    (a : ℝ) : Vanishing (cornerField D Q p q m a) := by
  let u := mul D (offset m a) p
  let v := u.add (mul D (constField C M (-1)) q)
  have he (l : Fin N) (x : E) :
      cornerField D Q p q m a l x =
      RingFlux.density D Q (q.add v) l x - RingFlux.density D Q q l x -
        RingFlux.density D (Q.shifted q) v l x := by
    by_cases hw : U.weight l x = 0
    · simp only [cornerField,RingFlux.density,hw,zero_mul,sub_zero]
    have hx := U.inside l (subset_tsupport _ hw)
    by_cases hm : x ∈ M (U.chart l)
    · have hb : v.bend (U.chart l) x =
          turnBend (p.bend (U.chart l) x) (p.angle (U.chart l) x)
            (fderiv ℝ (m.val (U.chart l)) x) (a - m.val (U.chart l) x) -
            q.bend (U.chart l) x := by
        simp only [v, AngleField.add, Pi.add_apply, const_bend, neg_one_smul, sub_eq_add_neg]
        dsimp only [u,mul]
        rw [offset_deriv m a hm]
        rfl
      have ha : v.angle (U.chart l) x =
          (a - m.val (U.chart l) x) • p.angle (U.chart l) x - q.angle (U.chart l) x := by
        simp only [v,u,AngleField.add,Pi.add_apply,mul,constField,offset,neg_one_smul,
          sub_eq_add_neg]
      simp only [cornerField,cornerError,triangle,RingFlux.density,AngleField.add,
        ClosedField.shifted,Pi.add_apply,hb,ha,mul_sub]
    simp only [cornerField,RingFlux.density,(D.off _ _ hx hm).fderiv_eq,fderiv_zero,
      Pi.zero_apply,corner_zero,flux_zero,mul_zero,sub_zero]
  rw [show cornerField D Q p q m a = _ from funext fun l => funext (he l)]
  exact density_add D Q q v

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
