import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskMeromorphic
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneStablePencil

/-! Degree of the formal sum of the canonical divisor and all the markings. -/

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

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace Orders

open SignedDegree Deligne.Adjunction

attribute [local instance] separated

local notation "X" => C.prestable.curve

variable {j : C.prestable.curve}
    (B : SignedDegree.Differential (Deligne.Adjunction.atlas C) j)


def location : Fin B.size ⊕ Fin n → Point X := Sum.elim (Disk.places B) C.prestable.marks

def amount : Fin B.size ⊕ Fin n → ℤ := Sum.elim (Disk.indices B) (fun _ => 1)

theorem lies_over (i) : location B i ≫ C.prestable.projection = 𝟙 _ := by
  cases i with
  | inl a => exact (B.localExpression a).base
  | inr a => exact C.prestable.section_eq a

theorem marks_injective :
    Function.Injective C.prestable.marks := by
  intro a b h
  by_contra hn
  let o := IsLocalRing.closedPoint ℂ
  exact Set.disjoint_left.mp (C.prestable.disjoint hn) (Set.mem_range_self o)
    ⟨o,congrArg (fun y : Point X => y o) h.symm⟩

open scoped Classical in
def marked (s : Point X) : ℕ :=
  if ∃ a, s = C.prestable.marks a then 1 else 0

theorem mass_eq (s : Point X) :
    System.mass (C := C) (location B) (amount B) s =
      Disk.atPoint B s + (marked (C := C) s : ℤ) := by
  classical
  unfold System.mass
  rw [Fintype.sum_sum_type]
  congr 1
  unfold marked
  split
  · rename_i h
    obtain ⟨a,rfl⟩ := h
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left (show C.prestable.marks a = location B (.inr a) from rfl)]
      rfl
    · intro b _ hn
      exact ite_eq_right fun he => hn (marks_injective (C := C) he.symm)
    simp
  · rename_i h
    push Not at h
    exact Finset.sum_eq_zero fun a _ => ite_eq_right (h a)

variable [Smooth C.prestable.projection]

theorem differential :
    ∃ j : X, Nonempty (SignedDegree.Differential (Deligne.Adjunction.atlas C) j) := by
  let _ := Moving.integral C
  let _ := C.prestable.proper
  have _ : Smooth (𝟙 _ ≫ C.prestable.projection) := by rw [Category.id_comp]; infer_instance
  have hd := RationalGluing.smooth_open_dimension C (𝟙 _)
  rw [Category.id_comp] at hd
  obtain ⟨j⟩ := (inferInstance : Nonempty X)
  exact ⟨j,Differential.exists_of_smooth (Deligne.Split.stable_fibre C).nodal
    (smoothAt_of_smooth _)⟩

theorem total_orders (S : System F C) (hs : ∀ i, (S.patch i).protects (location B)) :
    (∑ i, (System.mass (C := C) (location B) (amount B) ((S.disk i).point 0) : ℝ)) =
      2 * (g : ℝ) - 2 + n := by
  let _ := Moving.integral C
  rw [← Int.cast_sum,S.sum_mass (location B) (amount B) hs (lies_over B),Fintype.sum_sum_type]
  change (((∑ i, (B.localExpression i).order) + ∑ _ : Fin n, (1 : ℤ) : ℤ) : ℝ) = _
  rw [B.total (Deligne.Split.stable_fibre C)]
  simp

end Orders

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
