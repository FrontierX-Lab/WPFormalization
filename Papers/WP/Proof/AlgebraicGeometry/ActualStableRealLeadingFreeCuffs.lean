import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingTransversal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalGapFree

/-! An actual oriented root pair rules out orbifold isotropy on the marked parent. -/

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





variable {S : Fixed} {H : Subgroup S.G}

def FreeOn (H : Subgroup S.G) : Prop := ∀ y : S.X, Injective (fun v : H => v • y)

def Actual (H : Subgroup S.G) : Prop :=
  ∃ (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps) (p : S.Words),
    let D := census hS hd i σ
    H = MulAction.stabilizer S.G p ∧ (p ∈ range D.edgeCode ∨ p ∈ range D.bendCode)

theorem Actual.fixed {u : S.G} {y : S.X} (h : Actual (S := S) H) (hu : u ∈ H)
    (hy : u • y = y) : u = 1 := by
  obtain ⟨hS,hd,i,σ,p,rfl,hp⟩ := h
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep y
  let D := census hS hd i σ
  let E := census hS hd i ρ
  have hw := MulAction.mem_stabilizer_iff.mp hu
  rw [D.edge_stable E S.F,D.bend_stable E S.F] at hp
  rcases hp with ⟨e,rfl⟩|⟨e,rfl⟩
  · exact E.edge_free S.M S.act e u hw hy
  exact E.bend_free S.M S.act e u hw hy

theorem Actual.free (h : Actual (S := S) H) : FreeOn (S := S) H := by
  intro y u v e
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  exact h.fixed (H.mul_mem (H.inv_mem u.property) v.property)
    (y := y) (by rw [mul_smul,← show u.val • y = v.val • y from e,inv_smul_smul])

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
