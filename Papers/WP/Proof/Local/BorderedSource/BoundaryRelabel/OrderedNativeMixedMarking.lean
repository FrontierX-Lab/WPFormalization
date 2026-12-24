import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrderedNativeMixedBoundary
import Papers.WP.Proof.Local.ActualCutComponentFamily.Marked
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

/-! The ordered cusp and signed physical catalogues give a point of the
literal original mixed marked slice with the same actual chamber image. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking WP.V5.Local.FN
open WP.V5.NativeCoordinates WP.V5.ActualCutFibre WP.V5.CutComponentFamily WP.V5.Stage1.NativeQuotient
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n k : ℕ}
  (κ : Fin k → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
    (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤)
  (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "F" => orderedCut l.group κ
local notation "hS" => orderedCut_simple l.group κ hs
local notation "hD" => orderedCut_disjoint l.group κ hd
local notation "C" => cutData l.group κ hi hs hd hf β
local notation "α" => componentEquiv l.group κ hi hs hd hf β

variable (c : Fin (cutData l.group κ hi hs hd hf β).components)

local notation "v" => (α).symm c
local notation "z" => GlobalFactory.lift l.group F v
local notation "hz" => GlobalFactory.lift_mem l.group F v
local notation "Γc" => cutSurface Γ.val l F z
local notation "lC" => orderedNativeMixedLift Γ l κ hi hs hd hf β c
local notation "D" => pieceGroup l.group F z

private instance mixedChamberLiftDiscrete : DiscreteTopology (lC).group :=
  inferInstanceAs (DiscreteTopology D)
private instance mixedChamberLiftFree : IsCancelSMul (lC).group ℍ :=
  inferInstanceAs (IsCancelSMul D ℍ)

variable {a : ℕ} (e : Fin a ≃ {j : Fin n // (cutData l.group κ hi hs hd hf β).cuspVertex j = c})

private def actualCuspClassOrder : Fin a ≃ ParabolicCuspClass (lC).group :=
  e.trans ((Equiv.subtypeEquivRight fun _ => ((α).eq_symm_apply).symm).trans
    (markedCuspFiber l.group F β v).symm)

/-- Each ordered zero end has the original native cusp class of the same
actual chamber in the cofinite parent. -/
def orderedNativeMixedCusps : PeripheralSystem Γc a :=
  nativePeripheral Γc (lC) (actualCuspClassOrder Γ l κ hi hs hd hf β c e)

/-- Ambient promotion gives the exact label of every retained cusp. -/
theorem orderedNativeMixedCusps_label (j : Fin a) :
    finiteCutCuspClassMap l.group F z hz
      (WP.V5.Local.CoreEndsDictionary.peripheralCuspClass Γc (lC)
        (orderedNativeMixedCusps Γ l κ hi hs hd hf β c e) j) =
      β (e j).val := by
  let e' := Equiv.subtypeEquivRight (fun i : Fin n =>
    ((α).eq_symm_apply (y := GlobalFactory.cuspVertex l.group F (β i)) (x := c)).symm)
  let w := actualCuspClassOrder Γ l κ hi hs hd hf β c e j
  have hw : markedCuspFiber l.group F β v w = e' (e j) :=
    (markedCuspFiber l.group F β v).apply_symm_apply (e' (e j))
  calc
    _ = finiteCutCuspClassMap l.group F z hz w :=
      congrArg (finiteCutCuspClassMap l.group F z hz)
        (nativePeripheral_class Γc (lC) (actualCuspClassOrder Γ l κ hi hs hd hf β c e) j)
    _ = β (markedCuspFiber l.group F β v w).val :=
      (markedCuspFiber_forward l.group F β v w).symm
    _ = β (e j).val := congrArg (fun j => β j.val) hw

variable {b : ℕ} (f : Fin b ≃ {s : Fin k × Fin 2 // (cutData l.group κ hi hs hd hf β).edgeVertex s = c})

/-- The chosen original cofinite reference with prescribed cusp/waist
ordering marks the actual chamber in the literal mixed slice. -/
theorem ordered_native_mixed_chamber_marked_point
    {g : ℕ} (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val (a+b))
    (pants : ReferencePants R P g) (hg : (C).genus c = g) :
    ∃ (M : CoreMarking R Γc P (orderedNativeMixedCusps Γ l κ hi hs hd hf β c e)
        (orderedNativeMixedBoundary Γ l κ hi hs hd hf β c f))
      (rho : BorderedWP.MarkedRepresentation P
        (Fin.append (fun _ : Fin a => 0) (fun j => Classes.length l.group (κ (f j).val.1)))),
      rho.val = M.representation ∧ BorderedWP.markedImage rho = Γc := by
  let hCore := native_cofinite_pieceDomain_eq_core Γ l κ hs hd z hz
  let bd := orderedNativeMixedBoundary Γ l κ hi hs hd hf β c f
  let Q := orderedNativeMixedCusps Γ l κ hi hs hd hf β c e
  let C0 := finiteCutCoreCoordinates Γc (lC) (quotientGeometrySpecification_of_lift _ (lC))
    l.group hf F hS hD z hz rfl hCore
  obtain ⟨M⟩ := WP.V5.Local.MarkedReference.Classical.fixed_reference_marking Γc (lC) l.group
    hf F hS hD z hz rfl hCore Q bd R P pants hg
  have hI : (interior (CoreCover.coreDomain (Deck Γc))).Nonempty :=
    hCore ▸ pieceDomain_interior_nonempty l.group F z hz
  have hFinite : BorderedWP.convexCoreArea Γc ≠ ⊤ := core_finite_of_coordinates C0
  have hEq : bd.lengths = fun j => Classes.length l.group (κ (f j).val.1) :=
    funext (orderedNativeMixedBoundary_lengths Γ l κ hi hs hd hf β c f)
  have hAd := M.mixedAdmissible hI hFinite
  change BorderedWP.MixedAdmissible P (Fin.append (fun _ : Fin a => 0) bd.lengths)
    M.representation at hAd
  rw [hEq] at hAd
  exact ⟨M,⟨M.representation,hAd⟩,rfl,M.represented_surface_eq⟩

#print axioms orderedNativeMixedCusps_label
#print axioms ordered_native_mixed_chamber_marked_point

end WP.V5.BoundaryRelabelProposal
