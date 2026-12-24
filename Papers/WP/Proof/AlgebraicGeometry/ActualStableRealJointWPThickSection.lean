import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNodalMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeCollision

/-! A retained section is a closed subset with at most one source orbit in each fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

open Fibre Tail

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (R : P.Pairs) (B : Q.Pairs)
    {C : StableMarkedCurveFamily k g n}

def retainedSite (t : Fin n) : Set Q.Orbits :=
  {v | ∀ i y (hy : y ∈ (Q i).coordinates.domain),
    Q.orbit ⟨i, y, hy⟩ = v → F.density i t y = 0}

theorem mem_retainedSite (t : Fin n) (i : Index Z) {y : Model e}
    (hy : y ∈ (Q i).coordinates.domain) :
    Q.orbit ⟨i, y, hy⟩ ∈ F.retainedSite t ↔ collides (stableSystem hr) Q i t y := by
  refine ⟨fun h => (F.zero_iff hr i t hy).mp (h i y hy rfl),?_⟩
  intro hc j x hx he
  obtain ⟨a⟩ := (Q.orbit_eq ⟨j,x,hx⟩ ⟨i,y,hy⟩).mp he
  let W := F.fixed i hy (𝟙 _)
  have hp := (W.point_eq_iff t).mpr hc
  let _ := reduced_piece Q j
  obtain ⟨u,hu⟩ := W.reindex (Q.family j) ((Q j).coordinates.point x)
    ((Q j).coordinates.ground_eq hx) a
  apply (F.zero_iff hr j t hx).mpr
  exact (Lift.point_eq_iff _ t).mp (hu.trans hp)

theorem closed_retainedSite (t : Fin n) : IsClosed (F.retainedSite t) := by
  apply isOpen_compl_iff.mp
  apply (Q.orbit_isOpen _).mpr
  intro i
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hn : F.density i t y ≠ 0 :=
    fun h => hy ((F.mem_retainedSite t i y.property).mpr ((F.zero_iff hr i t y.property).mp h))
  filter_upwards [(continuous_subtype_val.tendsto y).eventually
    ((F.analytic_density i t y y.property).continuousAt.eventually_ne hn)] with w hw
  exact fun h => hw (h i w w.property rfl)

theorem unique_retainedSite (t : Fin n) (v : P.Orbits) :
    (F.retainedSite t ∩ F.orbitMap R B ⁻¹' {v}).Subsingleton := by
  obtain ⟨⟨j,x,hx⟩,rfl⟩ := P.orbit_surjective v
  have lift (w) (hw : w ∈ F.retainedSite t ∩ F.orbitMap R B ⁻¹' {P.orbit ⟨j,x,hx⟩}) :
      ∃ (A : Lift hr (P.curve j x)) (z : Q.Objects),
        A.point = (P.curve j x).prestable.marks t ∧ Q.orbit z = w ∧ Q.objectCurve z = A.source := by
    obtain ⟨⟨i,y,hy⟩,rfl⟩ := Q.orbit_surjective w
    have he : P.orbit (F.projectObject ⟨i,y,hy⟩) = P.orbit ⟨j,x,hx⟩ := hw.2
    obtain ⟨a⟩ := (P.orbit_eq _ _).mp he
    exact ⟨F.fixed i hy a,⟨i,y,hy⟩,
      ((F.fixed i hy a).point_eq_iff t).mpr ((F.mem_retainedSite t i hy).mp hw.1),rfl,rfl⟩
  intro u hu w hw
  obtain ⟨A,z,hz,he,he'⟩ := lift u hu
  obtain ⟨D,b,hb,hf,hf'⟩ := lift w hw
  obtain ⟨a,_,_⟩ := A.collision_unique (B' := D) t hz hb
  rw [←he,←hf,Q.orbit_eq,he',hf']
  exact ⟨a⟩

end Projection
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
