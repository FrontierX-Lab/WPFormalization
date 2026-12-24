import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingFreeCuffs

/-! The individual primitive Dehn shifts generate the full integer twist lattice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements





variable {S : Fixed} {m r : ℕ} {Z : Fin m → Fixed} {H : Subgroup S.G}
    {x : PositiveLengths r} {p : twists Z r → S.X}

/-- At zero twist, restriction records the child markings. The rest of the chart
is determined by commuting with the physical twist flow. -/
structure Cutting (H : Subgroup S.G) (Z : Fin m → Fixed)
    (x : PositiveLengths r) (p : twists Z r → S.X) where
  restriction : H →* groups Z
  onto : Surjective restriction
  injective : Injective p
  children : ∀ (u : H) (y : labels Z), ∃ s, p (s, restriction u • y) = u • p (0,y)
  commute : ∀ (u : H) (s t : Fin r → ℝ) (y z : labels Z),
    p (s,z) = u • p (0,y) → p (s + t,z) = u • p (t,y)
  periodic : ∀ (u : H), restriction u = 1 →
    ∃ n, ∀ y, p (physicalTwistPeriodVector x n,y) = u • p (0,y)
  dehn : ∀ i : Fin r, ∃ u : H, restriction u = 1 ∧
    ∀ y, p (physicalTwistPeriodVector x (Pi.single i 1),y) = u • p (0,y)

namespace Cutting

variable (C : Cutting (S := S) H Z x p)

theorem period_add (x : PositiveLengths r) (n m : Fin r → ℤ) :
    physicalTwistPeriodVector x (n + m) =
      physicalTwistPeriodVector x n + physicalTwistPeriodVector x m := by
  ext i
  simp [physicalTwistPeriodVector,add_mul]

theorem period_neg (x : PositiveLengths r) (n : Fin r → ℤ) :
    physicalTwistPeriodVector x (-n) = -physicalTwistPeriodVector x n := by
  ext i
  simp [physicalTwistPeriodVector]

def lattice : AddSubgroup (Fin r → ℤ) where
  carrier := {n | ∃ u : H, C.restriction u = 1 ∧
    ∀ t y, p (physicalTwistPeriodVector x n + t,y) = u • p (t,y)}
  zero_mem' := by
    refine ⟨1,map_one _,fun t y => ?_⟩
    have h : physicalTwistPeriodVector x 0 = 0 := by ext; simp [physicalTwistPeriodVector]
    rw [h,zero_add,one_smul]
  add_mem' := by
    rintro n m ⟨u,hu,he⟩ ⟨v,hv,hf⟩
    exact ⟨u*v,by rw [map_mul,hu,hv,one_mul],fun t y => by
      rw [period_add,add_assoc,he,hf,mul_smul]⟩
  neg_mem' := by
    rintro n ⟨u,hu,he⟩
    refine ⟨u⁻¹,by rw [map_inv,hu,inv_one],fun t y => ?_⟩
    rw [eq_inv_smul_iff,← he,period_neg,add_neg_cancel_left]

theorem basis_mem (i : Fin r) : Pi.single i 1 ∈ C.lattice := by
  obtain ⟨u,hu,he⟩ := C.dehn i
  exact ⟨u,hu,fun t y => C.commute _ _ t _ _ (he y)⟩

theorem period_mem (n : Fin r → ℤ) : n ∈ C.lattice := by
  have hn : n = ∑ i, n i • Pi.single i (1 : ℤ) := by
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    simp
  rw [hn]
  exact C.lattice.sum_mem (fun i _ => C.lattice.zsmul_mem (C.basis_mem i) _)

end Cutting
end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
