import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeCollision
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexCotangentZeroFrame

/-! The two actual marked cotangent lines are trivial along the collision divisor. -/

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

open Collision WP.Geometry.SectionConormal

variable [∀ i, LocallyOfFiniteType (Y i).ground] [∀ i, LocallyOfFiniteType (Z i).ground]
    {P : Pieces Y d} {Q : Pieces Z e} (hr : 2 < 2 * g + n)
    (F : Projection (stableSystem hr) Q P) (R : P.Pairs) (S : Q.Pairs)
    (t : Fin n) {p : Fin (n + 1)} {q : Fin 3}

theorem collides_at (i : Index Z) (x : Model e) (hx : x ∈ (Q i).coordinates.domain)
    (hz : coordinate i (F.derivative R S t) x = 0) :
    collides (stableSystem hr) Q i t x := by
  change F.density i t (complexify e ((complexify e).symm x)) = 0 at hz
  rw [ContinuousLinearEquiv.apply_symm_apply] at hz
  exact F.zero_collides hr i t hx hz

theorem tail_value (h : Forget.Tail.OnTail t p q)
    (b : unit k ≅ markedCotangent Forget.Tail.three q) (i : Index Z) :
    ∃ a : Γ((Q.family i).base, ⊤), ∀ x ∈ (Q i).coordinates.domain,
      coordinate i (F.derivative R S t) x = 0 →
      Forget.Tail.Value h b (Q.family i).family ((Q i).frames p)
        ((Q i).coordinates.point x) (complexPointEval ((Q i).coordinates.point x) a) := by
  let _ := reduced_piece Q i
  obtain ⟨a,ha⟩ := Forget.Tail.extend h b (Q.family i) hr ((Q i).frames p)
  refine ⟨a,fun x hx hz => ha _ ((Q i).coordinates.ground_eq hx) ?_⟩
  exact F.collides_at hr R S t i x hx hz

set_option maxHeartbeats 1200000 in
-- The comparison formula involves the exact cotangent frames of both source charts.
theorem zero_frame (h : Forget.Tail.OnTail t p q) :
    Nonempty (ZeroFrame (F.derivative R S t) p) := by
  obtain ⟨b⟩ := Forget.Tail.basis_exists q
  choose a ha using F.tail_value hr R S t h b
  let f := fun i (x : Model e) => complexPointEval ((Q i).coordinates.point x) (a i)
  refine ⟨⟨f,fun i x hx hz => (ha i x hx hz).nonzero,?_,?_⟩⟩
  · intro i j x y hx hy hz u
    have hz' := coordinate_zero (F.derivative R S t) hx hy hz u
    exact (ha i x hx hz).natural (ha j y hy hz') u
  intro i x hx _
  refine ⟨(Q i).coordinates.domain,(Q i).coordinates.isOpen.mem_nhds hx,
    f i,?_,fun _ _ _ => rfl⟩
  intro y hy
  have h' : AnalyticAt ℂ (f i) y :=
    (show RegularNear _ y from (Q i).coordinates.analytic y hy).self_of_nhds (a i)
  exact (h'.restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt

variable {N : ℕ} (U : FiniteCover Q N)

include U in
theorem retained_along :
    Nonempty (SectionAlongZeros (F.derivative R S t) (markedLine S t.succ)) :=
  (F.zero_frame hr R S t (q := 1) (Or.inr ⟨rfl,rfl⟩)).some.alongZeros U

include U in
theorem fresh_along :
    Nonempty (SectionAlongZeros (F.derivative R S t) (markedLine S 0)) :=
  (F.zero_frame hr R S t (q := 0) (Or.inl ⟨rfl,rfl⟩)).some.alongZeros U

end Projection


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
