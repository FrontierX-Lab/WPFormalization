import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowQuadraticBound

/-! Remove the simple pole of the actual fibre quadratic differential at a marked point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Fibre Metric Set
namespace Drop.Genus

variable {g n : ℕ} {hr : 2 < 2 * g + n} {i : Index (families hr)}
    {x : Model (WP.dimension g n)}
local notation "d₄" => WP.dimension g n
local notation "Y" => Pieces.curve (domains hr) i x
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size)

def fibre_residue (u : Model d₄) : ℂ :=
  limUnder (𝓝[≠] (0 : ℂ)) (fun z => z * fibre_quadratic hx S k u z)

def fibre_extension (u : Model d₄) : ℂ → ℂ :=
  Function.update (fun z => z * fibre_quadratic hx S k u z) 0 (fibre_residue hx S k u)

theorem fibre_extension_zero (u : Model d₄) :
    fibre_extension hx S k u 0 = fibre_residue hx S k u :=
  Function.update_self _ _ _

theorem fibre_extension_ne (u : Model d₄) {z : ℂ} (hz : z ≠ 0) :
    fibre_extension hx S k u z = z * fibre_quadratic hx S k u z :=
  Function.update_of_ne hz _ _

theorem fibre_extension_analytic (t : Fin n) (ht : (S.disk k).point 0 = (Y).prestable.marks t)
    (u : Model d₄) :
    AnalyticOnNhd ℂ (fibre_extension hx S k u) (ball 0 (S.disk k).small.r) := by
  let f := fun z => z * fibre_quadratic hx S k u z
  have hd : DifferentiableOn ℂ f (ball 0 (S.disk k).small.r \ {(0 : ℂ)}) := by
    intro z hz
    exact (differentiableAt_id.mul
      (fibre_quadratic_analytic hx S k u hz.1 hz.2).differentiableAt).differentiableWithinAt
  obtain ⟨C,_,hb⟩ := fibre_quadratic_bound hx S k t ht u
  have h : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) (fun z => ‖f z - f 0‖) := by
    refine isBoundedUnder_of_eventually_le (a := C) ?_
    filter_upwards [hb] with z hz
    simpa only [f,zero_mul,sub_zero,norm_mul,fibre_quadratic_norm] using hz
  have he := Complex.differentiableOn_update_limUnder_of_isLittleO
    (ball_mem_nhds 0 (S.disk k).small.pos) hd h.isLittleO_sub_self_inv
  exact fun _ hz => he.analyticAt (isOpen_ball.mem_nhds hz)

theorem fibre_residue_limit (t : Fin n) (ht : (S.disk k).point 0 = (Y).prestable.marks t)
    (u : Model d₄) :
    Tendsto (fun z => z * fibre_quadratic hx S k u z) (𝓝[≠] 0) (𝓝 (fibre_residue hx S k u)) := by
  have ha := fibre_extension_analytic hx S k t ht u 0 (mem_ball_self (S.disk k).small.pos)
  rw [← fibre_extension_zero hx S k u]
  refine (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact fibre_extension_ne hx S k u hz

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
