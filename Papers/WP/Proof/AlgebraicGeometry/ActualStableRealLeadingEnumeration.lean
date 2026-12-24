import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingRestrictedRep

/-! A component order and cuff permutations determine the complete child family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable


open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {n : ℕ} {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}


variable {k : ℕ}

structure Enumeration (D : MulticurveCutData n r) (k : ℕ) where
  index : Fin (k+1) ≃ Fin D.components
  root : Fin (k+1)
  genus : D.genus (index root) = 0
  cuffs : D.boundaryCount (index root) = 3
  perm : ∀ c, Equiv.Perm (Fin (D.boundaryCount c))

namespace Enumeration
variable {D : MulticurveCutData n r} (P : Enumeration D k)
    (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (L : Fin n → ℝ) (hp : ∀ i, 0 ≤ L i) (x : PositiveLengths r)

def family (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (L : Fin n → ℝ) (hp : ∀ i, 0 ≤ L i) (x : PositiveLengths r)
    (c : Fin D.components) : Fixed where
  g := D.genus c
  n := D.boundaryCount c
  hs := st c
  L := inherited D c L x.val ∘ (P.perm c).symm
  hp i := by
    dsimp only [comp_apply,inherited]
    cases (Fintype.equivFin (D.Boundary c)).symm ((P.perm c).symm i) with
    | inl j => exact hp j.val
    | inr j => exact (x.property j.val.1).le

theorem lengths (c : Fin D.components) :
    (P.family st L hp x c).L ∘ P.perm c = inherited D c L x.val := by
  funext i
  simp [family]

def residual : Residual (P.family st L hp x) k where
  pick := ⟨fun i => P.index (P.root.succAbove i),P.index.injective.comp
    Fin.succAbove_right_injective⟩
  omitted c hc := by
    obtain ⟨j,rfl⟩ := P.index.surjective c
    rcases Fin.eq_self_or_eq_succAbove P.root j with rfl|⟨i,rfl⟩
    · exact ⟨P.genus,P.cuffs⟩
    exact False.elim (hc ⟨i,rfl⟩)

def parts : Parts D (P.residual st L hp x).kids where
  index := P.index
  root := P.root
  pants := P.genus
  cuffs := P.cuffs
  genus _ := rfl
  ends _ := rfl

end Enumeration

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
