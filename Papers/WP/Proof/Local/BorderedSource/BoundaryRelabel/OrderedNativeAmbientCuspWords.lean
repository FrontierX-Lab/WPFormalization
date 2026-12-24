import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrderedNativeMixedMarking
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence

/-! The labelled native chamber cusp is the same signed primitive
conjugacy class after inclusion in its original ambient reference. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.CosetUnfolding WP.V5.ActualCutFibre WP.V5.Local.CoreMarking WP.V5.Stage1.CoherentLift
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n k : ℕ}
  (P : PeripheralSystem R.val n)
  (κ : Fin k → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
    (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤)

local notation "F" => orderedCut l.group κ
local notation "β" => peripheralCuspClassEquiv R.val l P
local notation "C" => cutData l.group κ hi hs hd hf β

local notation "v" c:max => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z" c:max => GlobalFactory.lift l.group F (v c)
local notation "hz" c:max => GlobalFactory.lift_mem l.group F (v c)
local notation "S" c:max => cutSurface R.val l F (z c)
local notation "lC" c:max => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "Q" c:max e:max => orderedNativeMixedCusps R l κ hi hs hd hf β c e

def orderedNativeAmbientDeckInclusion (c : Fin (C).components) : Deck (S c) →* Deck R.val :=
  Subgroup.inclusion (subgroupPSL_le R.val (cutStabilizer R.val l F (z c)))

/-- The actual signed chamber primitive belongs to the specified ambient
cusp class, including when the peripheral generators choose opposite signs. -/
theorem ordered_native_mixed_cusp_ambient_signed_word
    (c : Fin (C).components) {a : ℕ} (e : Fin a ≃ {j : Fin n // (C).cuspVertex j = c})
    (j : Fin a) :
    pslConjugateOrInverse (P.generator (e j).val)
      (orderedNativeAmbientDeckInclusion R l P κ hi hs hd hf c ((Q c e).generator j)) := by
  let m := lC c
  let T := Q c e
  let _ : IsCancelSMul m.group ℍ := inferInstanceAs (IsCancelSMul (pieceGroup l.group F (z c)) ℍ)
  let b := WP.V5.Local.CoreEndsDictionary.peripheralPrimitive (S c) m T j
  let b' := promotePieceParabolic l.group F (z c) (hz c) b
  let p := peripheralPrimitive R.val l P (e j).val
  have hClass : (Quotient.mk (parabolicCuspSetoid l.group) b' : ParabolicCuspClass l.group) =
      Quotient.mk (parabolicCuspSetoid l.group) p :=
    orderedNativeMixedCusps_label R l κ hi hs hd hf β c e j
  have hB : l.equivalence b'.val =
      orderedNativeAmbientDeckInclusion R l P κ hi hs hd hf c (T.generator j) := by
    apply Subtype.ext
    change (l.equivalence b'.val : PSL2) = (T.generator j : PSL2)
    calc
      _ = (QuotientGroup.mk (b'.val : SL(2,ℝ)) : PSL2) := (l.projects b'.val).symm
      _ = (m.equivalence b.val : PSL2) := m.projects b.val
      _ = _ := congrArg Subtype.val (m.equivalence.apply_symm_apply (T.generator j))
  have hP : l.equivalence p.val = P.generator (e j).val :=
    peripheralLift_project R.val l P (e j).val
  obtain ⟨d,h | h⟩ := (parabolicCuspClass_eq_iff l.group p b').mp hClass.symm
  · exact ⟨l.equivalence d,Or.inl (by simpa only [map_mul,map_inv,hB,hP] using congrArg l.equivalence h)⟩
  · exact ⟨l.equivalence d,Or.inr (by simpa only [map_mul,map_inv,hB,hP] using congrArg l.equivalence h)⟩

#print axioms ordered_native_mixed_cusp_ambient_signed_word

end WP.V5.BoundaryRelabelProposal
