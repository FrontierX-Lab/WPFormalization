import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedDifferentEnds

/-! Each residual code has a pair of distinct simple waist axes. -/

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

namespace Trinion

open FreeGroup (of)

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w}

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local.Statements

variable (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)
local notation "D" => census hS hd i σ


open WP.V5.Local.BorderedWP WP.V5.Local.CoreCover
open WP.V5.Local.WeilPetersson WP.V5.Local.CoreEndsDictionary
open WP.V5.Stage1.FermiCollar

local notation "Δ" => Fixed.lift σ
local notation "δ" => mixedFrickeNativeDeckEquiv σ Δ

include hS hd in
theorem different_ends (hr : 1 < pantsDimension S.g S.n ∨ 1 < S.n) {x y : Deck Γ}
    (hx : pslConjugateOrInverse (S.P.generator i) x)
    (v : Walk.Loop (Δ).group (δ y)) (hy : Walk.InteriorWord S y) :
    ¬ pslConjugateOrInverse y (y * x) := by
  have hh (j k : Fin 1) (h : j ≠ k) : False := h (Subsingleton.elim j k)
  obtain ⟨A,hA,he⟩ := Walk.pull σ Δ hS (fun _ : Fin 1 => y) (fun _ => v) (fun _ => hy)
    (fun j k e => (hh j k e).elim) (fun j k e => (hh j k e).elim)
  let l := classicalLift (Deck Γ) (S.Source).val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Γ) S.Source.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ) S.Source.val.property.2
  let ι : Fin 1 ↪ Fin (pantsDimension S.g S.n) :=
    ⟨fun _ => ⟨0,by omega⟩, fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨P,hP,_⟩ := exists_actual_reference_pants_extending_simple_cut S.Source l S.P
    (actualWPPants S.g S.n S.hs) A hA ι
  apply Full.different ⟨P⟩ l hr i (ι 0) hx
  change pslConjugateOrInverse (P.axis (ι 0)).deck y
  rw [hP,he]
  exact pslConjugateOrInverse_equivalence.refl _

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
