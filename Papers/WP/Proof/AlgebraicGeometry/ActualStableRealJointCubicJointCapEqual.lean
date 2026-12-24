import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapApart

/-! Transport equality of degree-two classes through change of labels and enlargement of charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open Transfer

variable {d k : ℕ} {ι : Type} {Y : ι → Family g n}
    [∀ i, LocallyOfFiniteType (Y i).ground] {P : Pieces Y d}
    (R : P.Pairs) (ha : StableMarkedFamilyOver.chartAtlas Y)
    (hr : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n))

local notation "V" => RealModel d
local notation "c" => complexify d
local notation "D" => realDiagram R

theorem moved_equal {w z : (D).closedForms 2}
    (h : (D).evenCohomologyClass 1 w = (D).evenCohomologyClass 1 z) :
    (D).evenCohomologyClass 1 (movedClosed R ha hr σ 2 w) =
      (D).evenCohomologyClass 1 (movedClosed R ha hr σ 2 z) := by
  have he : ((D).exactForms 2).mkQ w = ((D).exactForms 2).mkQ z :=
    DirectSum.of_injective (β := (D).evenClass) 1 h
  have hx : w - z ∈ (D).exactForms 2 := (Submodule.Quotient.eq _).mp he
  rw [(D).exactForms_succ 1] at hx
  obtain ⟨η,hη⟩ := hx
  have hd : (D).differential 1 η = w.val - z.val := congrArg Subtype.val hη
  apply congrArg (DirectSum.of (D).evenClass 1)
  apply (Submodule.Quotient.eq _).mpr
  rw [← map_sub, (D).exactForms_succ 1]
  refine ⟨movedLinear R ha hr σ 1 η, Subtype.ext ?_⟩
  exact (moved_differential R ha hr σ η).trans (congrArg (movedLinear R ha hr σ 2) hd)

omit [∀ i, LocallyOfFiniteType (Y i).ground] in
theorem promote_equal {Q : Pieces Y d} {S : Q.Pairs}
    (H : Inside R S) {w z : (D).closedForms 2}
    (h : (D).evenCohomologyClass 1 w = (D).evenCohomologyClass 1 z) :
    (realDiagram S).evenCohomologyClass 1 (promote H w) =
      (realDiagram S).evenCohomologyClass 1 (promote H z) := by
  have he : ((D).exactForms 2).mkQ w = ((D).exactForms 2).mkQ z :=
    DirectSum.of_injective (β := (D).evenClass) 1 h
  have hx : w - z ∈ (D).exactForms 2 := (Submodule.Quotient.eq _).mp he
  rw [(D).exactForms_succ 1] at hx
  obtain ⟨η,hη⟩ := hx
  have hd : (D).differential 1 η = w.val - z.val := congrArg Subtype.val hη
  apply congrArg (DirectSum.of (realDiagram S).evenClass 1)
  apply (Submodule.Quotient.eq _).mpr
  rw [← map_sub, (realDiagram S).exactForms_succ 1]
  refine ⟨Transfer.extend H η, Subtype.ext ?_⟩
  symm
  refine Transfer.unique H (w.val - z.val) ((realDiagram S).differential 1
    (Transfer.extend H η)) fun i x hx => ?_
  have hη' : (Transfer.extend H η).val i =ᶠ[𝓝 x] η.val i :=
    (((D).chartOpen i).eventually_mem hx).mono fun _ hy => value_inside H η hy
  rw [← hd]
  change ((D).chart i).indicator (extDeriv (η.val i)) x =
    ((realDiagram S).chart i).indicator (extDeriv ((Transfer.extend H η).val i)) x
  rw [Set.indicator_of_mem hx,Set.indicator_of_mem (H.sub _ hx),hη'.extDeriv_eq]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
