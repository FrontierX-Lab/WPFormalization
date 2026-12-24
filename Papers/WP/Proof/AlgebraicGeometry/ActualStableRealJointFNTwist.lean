import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNDarboux

/-! The real physical twist vector and the one-form contraction test for density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)
open Matrix
variable {d : ℕ}
local notation "I" => Fin d ⊕ Fin d

def ordered (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (2 * d) :=
  finSumFinEquiv.trans (finCongr (two_mul d).symm)

def twist (i : Fin d) := frame (ordered d) (.inr i)

variable (g n)

theorem split_length (x : V) (i : Fin (WP.dimension g n)) :
    (split g n x).1 i = x (ordered _ (.inl i)) := rfl

theorem split_twist (x : V) (i : Fin (WP.dimension g n)) :
    (split g n x).2 i = x (ordered _ (.inr i)) := rfl

theorem split_twist_left (i j : Fin (WP.dimension g n)) :
    (split g n (twist i)).1 j = 0 := by
  rw [split_length,twist,frame_apply]
  simp [Pi.basisFun_apply]

theorem split_twist_right (i j : Fin (WP.dimension g n)) :
    (split g n (twist i)).2 j = if j = i then 1 else 0 := by
  rw [split_twist,twist,frame_apply]
  simp [Pi.basisFun_apply,Pi.single_apply,eq_comm]

variable {g n}

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)

theorem twist_affine (ρ σ : BorderedWP.MarkedRepresentation P L) (i : Fin (WP.dimension g n))
    (t : ℝ) (h : BorderedWP.PhysicalTwistRelation D i ρ σ t) :
    coords F (BorderedWP.toMarkedClass σ) =
      coords F (BorderedWP.toMarkedClass ρ) + t • twist i := by
  apply (split g n).injective
  rw [coords_twist F ρ σ i t h]
  apply Prod.ext
  · funext j
    rw [split_length,split_length,Pi.add_apply,Pi.smul_apply,← split_length g n (twist i),
      split_twist_left,smul_zero, add_zero]
  funext j
  rw [split_twist,Pi.add_apply,Pi.smul_apply,← split_twist g n (twist i),split_twist_right,
    ← split_twist g n (coords F (BorderedWP.toMarkedClass ρ))]
  simp [smul_eq_mul]

def Contractions (g n : ℕ) (α : Alt (WP.dimension g n) 2)
    (A : RealModel (WP.dimension g n) →L[ℝ] RealModel (WP.dimension g n)) : Prop :=
  ∃ s : Fin (WP.dimension g n) → ℝ, (∀ i, s i * s i = 1) ∧
    ∀ i u, α ![A u,A (twist i)] = s i * (split g n u).1 i

theorem signed_jacobian {α : Alt (WP.dimension g n) 2} {A : V →L[ℝ] V}
    (h : Contractions g n α A) (ha : 0 ≤ liouville α) :
    |A.det| * liouville α = 1 := by
  obtain ⟨s,hs,hc⟩ := h
  have e (u : V) (i : Fin (WP.dimension g n)) :
      α.compContinuousLinearMap A ![u,twist i] = s i * (split g n u).1 i := by
    change α (A ∘ ![u,twist i]) = _
    rw [show A ∘ ![u,twist i] = ![A u,A (twist i)] by funext j; fin_cases j <;> rfl,hc]
  have h₁ (i j : Fin (WP.dimension g n)) :
      α.compContinuousLinearMap A ![frame (ordered _) (.inl i),twist j] =
        Matrix.diagonal s i j := by
    rw [e,split_length,frame_apply]
    by_cases h : i = j
    · subst i
      simp [Pi.basisFun_apply]
    simp [Pi.basisFun_apply,h,Ne.symm h]
  have h₂ (i j : Fin (WP.dimension g n)) :
      α.compContinuousLinearMap A ![twist i,twist j] = 0 := by
    rw [e,split_twist_left,mul_zero]
  obtain ⟨K,hK,hE⟩ := signed_darboux (ordered _) _ s hs h₁ h₂
  exact jacobian_of_darboux α A K hK ha hE

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
