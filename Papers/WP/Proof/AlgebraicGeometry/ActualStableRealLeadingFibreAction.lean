import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingKernelEquiv

/-! The child markings and integer twist parameters account for the full stabilizer. -/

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

namespace Cutting

variable (C : Cutting (S := S) H Z x p)

def liftChild (a : groups Z) := (C.onto a).choose

theorem liftChild_spec (a : groups Z) : C.restriction (C.liftChild a) = a :=
  (C.onto a).choose_spec

def index (v : groups Z × (Fin r → ℤ)) : H := (C.translate v.2).val * C.liftChild v.1

theorem index_restriction (v : groups Z × (Fin r → ℤ)) : C.restriction (C.index v) = v.1 := by
  have hh : C.restriction (C.translate v.2).val = 1 := (C.translate v.2).property
  rw [index,map_mul,hh,one_mul,C.liftChild_spec]

theorem index_injective : Injective C.index := by
  rintro ⟨a,n⟩ ⟨b,m⟩ h
  have he : a = b := (C.index_restriction (a,n)).symm.trans
    ((congrArg C.restriction h).trans (C.index_restriction (b,m)))
  subst b
  exact Prod.ext rfl (C.translate_injective (Subtype.ext (mul_right_cancel h)))

theorem index_surjective (hf : FreeOn (S := S) H) : Surjective C.index := by
  intro u
  let a := C.restriction u
  have hh : u * (C.liftChild a)⁻¹ ∈ C.restriction.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,C.liftChild_spec]
    exact mul_inv_cancel _
  obtain ⟨n,hn⟩ := C.translate_surjective hf ⟨_,hh⟩
  refine ⟨(a,n),?_⟩
  rw [index]
  dsimp only
  rw [hn]
  exact inv_mul_cancel_right _ _

def offset (a : groups Z) (y : labels Z) := (C.children (C.liftChild a) y).choose

theorem offset_action (a : groups Z) (t : Fin r → ℝ) (y : labels Z) :
    p (C.offset a y + t,a • y) = C.liftChild a • p (t,y) := by
  apply C.commute
  have h := (C.children (C.liftChild a) y).choose_spec
  change p (C.offset a y,C.restriction (C.liftChild a) • y) = _ at h
  rw [C.liftChild_spec] at h
  exact h

theorem index_action (a : groups Z) (n : Fin r → ℤ) (t : Fin r → ℝ) (y : labels Z) :
    p (C.offset a y + physicalTwistPeriodVector x n + t,a • y) =
      C.index (a,n) • p (t,y) := by
  rw [add_comm (C.offset a y),add_assoc,C.translate_action,C.offset_action]
  exact (mul_smul _ _ _).symm

include C in
theorem fibre {η : Measure S.X} (h : Actual (S := S) H)
    (hp : MeasurePreserving p (input Z r) η) : Fibre (S := S) H (labelsOf Z x) η :=
  ⟨m,r,Z,x,rfl,Equiv.ofBijective C.index ⟨C.index_injective,C.index_surjective h.free⟩,
    C.offset,p,hp,C.index_action⟩

end Cutting
end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
