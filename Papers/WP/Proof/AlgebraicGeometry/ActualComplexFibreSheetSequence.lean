import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSheetBijection

/-! A numbered list of patches which preserves their labels and their shares. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch
open Forget

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : LocalMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision e M N} {h : e = d + 1}



namespace Blocks
variable {u : Cutoff Q} {v : Cutoff P} (A : Blocks F h u v)

def code : A.Item → ℕ := @Encodable.encode A.Item (Encodable.ofCountable A.Item)

theorem code_injective : Function.Injective A.code :=
  @Encodable.encode_injective A.Item (Encodable.ofCountable A.Item)

def sequence : ℕ → Patch e :=
  Function.extend A.code A.part (fun _ => Patch.empty e)

theorem entry (i : A.Item) : A.sequence (A.code i) = A.part i :=
  A.code_injective.extend_apply _ _ i

theorem missing (n : ℕ) (h : ¬ ∃ i, A.code i = n) : A.sequence n = Patch.empty e :=
  Function.extend_apply' _ _ _ h

theorem branch (n : ℕ) : BranchAt F h u v (A.sequence n) := by
  by_cases hn : ∃ i, A.code i = n
  · obtain ⟨i,rfl⟩ := hn
    rw [A.entry]
    exact follows.branch F h u v (A.labelled i)
  rw [A.missing n hn]
  exact fun _ hy => hy.elim

theorem sum_sequence (x : RealModel e) :
    (∑' n, ((A.sequence n).share x : ℝ≥0∞)) = ∑' i, ((A.part i).share x : ℝ≥0∞) := by
  classical
  refine tsum_eq_tsum_of_ne_zero_bij (fun i => A.code i.val)
    (fun i j h => Subtype.ext (A.code_injective h)) ?_ (fun i => by rw [A.entry])
  intro n hn
  change ((A.sequence n).share x : ℝ≥0∞) ≠ 0 at hn
  by_cases h : ∃ i, A.code i = n
  · obtain ⟨i,rfl⟩ := h
    exact ⟨⟨i,fun h => hn (by rw [A.entry];exact h)⟩,rfl⟩
  exact False.elim (hn (by simp [A.missing n h, Patch.empty]))

theorem regular_sum (hr : Regular F) :
    ∀ᵐ x, (∑' n, ((A.sequence n).share x : ℝ≥0∞)) =
      (Function.support u.realWeight).indicator (shareAt F u v) x := by
  filter_upwards [hr u.target] with x hx
  exact (A.sum_sequence x).trans (A.total (fun hs => hx (u.inside (u.supportReal hs))))

end Blocks

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
