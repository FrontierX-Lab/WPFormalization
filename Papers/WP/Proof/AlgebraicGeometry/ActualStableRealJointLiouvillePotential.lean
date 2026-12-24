import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleCanonical

/-! A pair of local frames defines a potential with the required Levi form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman

open WP.Geometry.Cohomology
open Relative

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E} (C : Relative.Cover ι J x)

local notation "a₀" => ver E 1
local notation "b₀" => ver E Complex.I
local notation "Z" => (ver E 1, ver E Complex.I)
variable {C} (A : Curvature C)



variable (hJ : ∀ u, J (J u) = -u) {φ : ι → E × ℂ → ℝ}
    (hs : ∀ i, ContDiff ℝ ∞ (φ i)) (ht : Transition C φ)
    {f g : Relative.Field C}

def SectionPair (φ : ι → E × ℂ → ℝ) (f g : Relative.Field C) : Prop :=
  ∀ i z, (x, z) ∈ tsupport (C.weight i i) →
    Gauge (prodJ J) (-φ i) (f.val i) id (x, z) ∨ Gauge (prodJ J) (-φ i) (g.val i) id (x, z)

theorem canonical_separate (h : SectionPair φ f g) :
    C.Separate f (canonical hJ hs ht) g := by
  intro i z hz
  have hk (b : Relative.Field C) (hb : Gauge (prodJ J) (-φ i) (b.val i) id (x, z)) (u v) :
      hessian (product J) (b.val i) u v (x, z) =
        coefficients ((canonical hJ hs ht).form i) u v (x, z) := by
    have hp : ContDiff ℝ ∞ (-φ i) := (hs i).neg
    have hd := gauge_pull hb hp (b.smooth i) (Eventually.of_forall fun _ => contDiffAt_id)
      (Eventually.of_forall fun _ _ => by rw [fderiv_id]; rfl) u v
    rw [hessian_opposite,fderiv_id] at hd
    rw [canonical_coeff]
    exact hd.symm
  exact (h i z hz).imp (hk f) (hk g)

def localHeight (f g : Relative.Field C) :=
  C.height f (canonical hJ hs ht) g hJ

theorem canonical_levi
    (hm : ∀ i z, locus C i z → HalfPlaneMetric (φ i) (x, z))
    (h : SectionPair φ f g) (u v : E) :
    2 * π ^ 2 * hessian J (localHeight hJ hs ht f g) u v x = integrated C φ u v :=
  (canonical_hyperbolic hJ hs ht hm).height u v hJ (canonical_separate hJ hs ht h)

theorem canonical_positive
    (hm : ∀ i z, locus C i z → HalfPlaneMetric (φ i) (x, z))
    (h : SectionPair φ f g) (hw : ∀ i z, 0 ≤ C.weight i i (x, z)) (u : E)
    (hd : ∃ i z, 0 < C.weight i i (x, z) ∧ tangent J (φ i) u (x, z) ≠ 0) :
    0 < hessian J (localHeight hJ hs ht f g) u (J u) x := by
  have hi := C.integrable_square f _ u (J u) g hJ (canonical_separate hJ hs ht h)
  have hp := positive (canonical_hyperbolic hJ hs ht hm) hJ hw u hi hd
  rw [← canonical_levi hJ hs ht hm h] at hp
  exact pos_of_mul_pos_right hp (by positivity)

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
