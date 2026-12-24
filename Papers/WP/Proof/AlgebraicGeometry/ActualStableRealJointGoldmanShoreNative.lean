import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreDescriptor
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickePSLInvariant
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceChamberMarkedWords

/-! Conjugation of the actual representation and labels of a cut piece. -/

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

namespace Shore

variable {n k : ℕ} {R T : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {Q : PeripheralSystem T.val k} {L : Fin k → ℝ}

theorem marked_conjugate (ρ : BorderedWP.MarkedRepresentation Q L) (d : PSL2) :
    ∃ r : BorderedWP.MarkedRepresentation Q L, ∀ b, r.val.hom b = d * ρ.val.hom b * d⁻¹ := by
  let Z := {i | L i = 0}
  let l : LengthFace k Z :=
    ⟨L,fun i => ⟨fun h => h,fun h => (ρ.property.nonnegative i).lt_of_ne (Ne.symm h)⟩⟩
  let p : TotalRepresentation Q Z := ⟨(l,ρ.val),ρ.property⟩
  obtain ⟨⟨⟨m,r⟩,hr⟩,_,_,hm,he⟩ := actual_fricke_postconjugates Q Z p d
  change m = l at hm
  subst m
  exact ⟨⟨r,hr⟩,he⟩

structure NativeSide (P : PeripheralSystem R.val n) (Γ : SurfaceGroup)
    (h : Deck Γ ≤ Deck R.val) (v : Deck R.val) (k : ℕ) where
  hk : 3 ≤ k
  T : CofiniteSurfaceGroup
  Q : PeripheralSystem T.val k
  pos : ∀ j, PositiveParabolicPSL (Q.generator j : PSL2)
  L : Fin k → ℝ
  ρ : BorderedWP.MarkedRepresentation Q L
  f : Deck T.val ≃* Deck Γ
  proj : ∀ w, ρ.val.hom w = (f w : PSL2)
  j : Fin k
  length_pos : 0 < L j
  length_zero : ∀ i, i ≠ j → L i = 0
  cuff : ∃ d : Deck Γ, pslConjugateOrInverse (f (Q.generator j)) d ∧
    Subgroup.inclusion h d = v
  periph : ∀ i, i ≠ j → Peripheral P (Subgroup.inclusion h (f (Q.generator i)))

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
