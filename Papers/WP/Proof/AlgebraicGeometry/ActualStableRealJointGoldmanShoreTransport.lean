import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreNative

/-! Transport the native side to the literal adjacent component of the physical axis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut
namespace Shore

variable {n k : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {Γ : SurfaceGroup} {h : Deck Γ ≤ Deck R.val} {v : Deck R.val}

theorem NativeSide.toSingle (A : NativeSide P Γ h v k) (a : PSLAxis R.val)
    (c : CutComponent a) (d : Deck R.val)
    (H : Deck Γ ≃* componentStabilizer a c)
    (hH : ∀ b, (H b).val = d * Subgroup.inclusion h b * d⁻¹)
    (hw : d * v * d⁻¹ = a.deck ∨ d * v * d⁻¹ = a.deck⁻¹) :
    Nonempty (SingleChamber P a c k) := by
  obtain ⟨r,hr⟩ := marked_conjugate A.ρ (d : PSL2)
  refine ⟨⟨A.hk,A.T,A.Q,A.pos,A.L,r,A.f.trans H,?_,A.j,A.length_pos,A.length_zero,?_,?_⟩⟩
  · intro b
    rw [hr,A.proj,MulEquiv.trans_apply,hH]
    rfl
  · obtain ⟨g,hg,hg'⟩ := A.cuff
    obtain ⟨x,hx⟩ := pslConjugate_symm hg
    have he : (H g).val = a.deck ∨ (H g).val = a.deck⁻¹ := by rw [hH,hg']; exact hw
    refine ⟨H x,?_⟩
    rw [MulEquiv.trans_apply]
    rcases hx with hx | hx <;> rw [hx,map_mul,map_mul,map_inv] <;>
      simp only [map_inv,Subgroup.coe_mul,Subgroup.coe_inv] <;>
      rcases he with he | he <;> simp [he]
  intro i hi
  obtain ⟨l,b,hb⟩ := A.periph i hi
  refine ⟨l,d * b,?_⟩
  rw [MulEquiv.trans_apply,hH]
  rcases hb with hb | hb
  · left; rw [hb]; group
  right; rw [hb]; group

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
