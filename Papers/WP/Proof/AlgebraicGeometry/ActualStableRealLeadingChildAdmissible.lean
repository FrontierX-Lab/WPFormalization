import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingInheritedLengths

/-! Literal restriction to a chamber is admissible at the inherited boundary vector. -/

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
variable {S : Fixed} {w : S.Words} (l : SL2Lift (Deck S.Source.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ i)).axis) (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)

local notation "Γ" => S.Source.val
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "hsimple" => nativeReferencePSLAxes_simple Γ l κ hs hd
local notation "β" => peripheralCuspClassEquiv Γ l S.P
local notation "Q" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" c:max => FiniteCut.GlobalFactory.lift l.group F
  ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "G" c:max => cutSurface Γ l F (z c)
local notation "m" c:max => orderedNativeMixedLift S.Source l κ hi hs hd hf β c
local notation "I" c:max => originalNativeRegluingStabilizer S.Source l S.P κ hi hs hd hf c

local notation "hz" c:max =>
  GlobalFactory.lift_mem l.group F ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "hSub" c:max =>
  original_finite_cut_deck_inclusion S.Source l F (z c) (G c) (m c) rfl
local notation "ord₀" c:max => originalPieceCuspWallOrder Q c
local notation "ce" c:max => (Fintype.equivFin {j : Fin S.n // (Q).cuspVertex j = c}).symm
local notation "be" c:max => (Fintype.equivFin {j : Fin r × Fin 2 // (Q).edgeVertex j = c}).symm
local notation "place" M:max c:max => markedChamberDeckEmbedding M (hSub c)

theorem child_admissible (c : Fin (Q).components) (Z : Fixed)
    (idx : Fin ((Q).boundaryCount c) ≃ Fin Z.n)
    (M : ChildMarking S.Source l κ hi hs hd hf S.P c Z idx)
    (x : Fin r → ℝ) (ρ : S.Reps)
    (hx : ∀ j, physicalLength (ρ.val.hom (a j).deck) = x j)
    (hL : Z.L ∘ idx = inherited Q c S.L x) :
    BorderedWP.MixedAdmissible Z.P Z.L (restrictMarkedHolonomy (place M c) ρ.val) := by
  let e := (ord₀ c).trans idx
  let P := reindexPeripheral Z.P e
  let Ce := {j : Fin S.n // (Q).cuspVertex j = c}
  let Be := {j : Fin r × Fin 2 // (Q).edgeVertex j = c}
  let j (i : Fin (Fintype.card Ce)) := ((ce c) i).val
  have hCore := native_cofinite_pieceDomain_eq_core S.Source l κ hs hd (z c) (hz c)
  have hN : (_root_.interior (CoreCover.coreDomain (Deck (G c)))).Nonempty :=
    hCore ▸ pieceDomain_interior_nonempty l.group F (z c) (hz c)
  have hLabel (i : Fin (Fintype.card Ce)) : pslConjugateOrInverse (S.P.generator (j i))
      ((place M c) (P.generator (Fin.castAdd (Fintype.card Be) i))) := by
    have h : (ord₀ c) (Fin.castAdd (Fintype.card Be) i) =
        Fintype.equivFin ((Q).Boundary c) (.inl ((ce c) i)) := by
      simp [originalPieceCuspWallOrder,Be]
      rfl
    change pslConjugateOrInverse _ ((place M c) (Z.P.generator
      (idx ((ord₀ c) (Fin.castAdd (Fintype.card Be) i)))))
    rw [h]
    exact original_reference_marked_chamber_cusp_word_reindex S.Source l κ hi hs hd hf S.P
      c idx Z.P M ((ce c) i)
  have hAd := actual_markedChamber_restriction_mixedAdmissible M (hSub c) ρ j hLabel hN
  have he : Z.L ∘ e = actualMarkedChamberLengths M (hSub c) ρ j := by
    change (Z.L ∘ idx) ∘ (ord₀ c) = _
    rw [hL,inherited_order]
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro u
      rw [actualMarkedChamberLengths,Fin.append_left,Fin.append_left]
    intro u
    rw [actualMarkedChamberLengths,Fin.append_right,Fin.append_right]
    have h : (ord₀ c) (Fin.natAdd (Fintype.card Ce) u) =
        Fintype.equivFin ((Q).Boundary c) (.inr ((be c) u)) := by
      simp [originalPieceCuspWallOrder,Ce]
      rfl
    change x ((be c) u).val.1 = physicalLength (ρ.val.hom ((place M c)
      (Z.P.generator (idx ((ord₀ c) (Fin.natAdd (Fintype.card Ce) u))))))
    rw [h,← hx]
    exact (markedPhysicalLength_eq_of_signed_conjugate ρ.val
      (original_reference_marked_chamber_boundary_word_reindex S.Source l κ hi hs hd hf S.P
        c idx Z.P M ((be c) u))).symm
  exact unindexMixedAdmissible Z.P e Z.L _ (he.symm ▸ hAd)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
