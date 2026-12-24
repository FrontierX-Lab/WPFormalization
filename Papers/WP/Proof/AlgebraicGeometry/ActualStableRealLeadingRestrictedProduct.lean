import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingDropRoot

/-! Take the actual restriction homomorphism on a labelled trivalent cut. -/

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
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}


variable {Y : Fin d → Fixed} {m : ℕ}

open MeasureTheory
variable {E : Type} [MeasurableSpace E] {μ : Measure E}
variable {V : LengthView μ r} {pr : ℝ × ℝ → E} {A : Adapted S V w pr}

local notation "H" => MulAction.stabilizer S.G w
local notation "G₀" U:max b:max => referenceOrderedOrientedStabilizer (U).M b

structure Restricted (S : Fixed) (w : S.Words) (a : Fin r → PSLAxis S.Source.val)
    (Y : Fin d → Fixed) where
  chamber : RootChamber S w a
  embed : ∀ c, Deck (Y c).Source.val →* Deck S.Source.val
  action : G₀ S a →* groups Y
  onto : Surjective action
  noncyclic : ∀ v : Vertex S.Source.val a, ¬IsCyclic (CutTree.componentStabilizer S.Source.val a v)
  kernel : ∀ (k : G₀ S a) (f : S.M.geometricAut), mappingClassOf S.P S.M f = k.val.val →
    (action k = 1 ↔ ∀ v : Vertex S.Source.val a, ∃ b : Deck S.Source.val, ∀ z : Deck S.Source.val,
      z • v = v → f.val z = b * z * b⁻¹)
  equivariant : ∀ (k : G₀ S a) (f : S.M.geometricAut), mappingClassOf S.P S.M f = k.val.val →
    ∀ c (ρ : Representation S.Source) (x y : (Y c).Reps),
      x.val = restrictMarkedHolonomy (embed c) ρ →
      y.val = restrictMarkedHolonomy (embed c) ⟨ρ.hom.comp f.val.symm.toMonoidHom⟩ →
      BorderedWP.toMarkedClass y = action k c • BorderedWP.toMarkedClass x

namespace Restricted

variable (F : Restricted S w a Y) (K : NeckCut S r w) (ha : K.axis = a)
    (R : Residual Y m)

def project : H →* groups R.kids :=
  R.project.comp (F.action.comp (K.carrier ha F.chamber).toMonoidHom)

theorem surjective : Surjective (F.project K ha R) :=
  R.onto.comp (F.onto.comp (K.carrier ha F.chamber).surjective)

theorem exactness (C : A.Rim) (hC : C.axis = a) :
    (F.project K ha R).ker = Subgroup.closure C.generators := by
  cases hC
  apply C.exactness _ _ F.chamber.first F.noncyclic
  intro u f hf
  change R.project (F.action (K.carrier _ F.chamber u)) = 1 ↔ _
  rw [← R.project.map_one,R.faithful.eq_iff]
  exact F.kernel _ f (hf.trans (K.carrier_val _ F.chamber u).symm)

end Restricted

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
