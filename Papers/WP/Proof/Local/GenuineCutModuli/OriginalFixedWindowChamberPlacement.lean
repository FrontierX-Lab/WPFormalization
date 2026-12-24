import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientCutDescriptor
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalPlacedChamberHolonomy
import Papers.WP.Proof.Local.DisjointCarriers.SewnPieceReadout

/-! The literal factory choice of a chamber lift agrees with the cut-data
reindexing when the windows record the same native primitive tuple. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 400000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.ActualCutFibre WP.V5.CutComponentFamily
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {g n r : ℕ} (X : G.Moduli g n (fun _ => 0))

local notation "B" => A.model g n X
local notation "m" => chosenSourceLift (B).surface
local notation "hComplete" => hc g n X
local notation "hArea" => source_lift_finite_area (B).surface hComplete (m)
local instance windowTransportDiscrete : DiscreteTopology (m).group :=
  source_lift_discrete (B).surface (m)
local instance windowTransportFree : IsCancelSMul (m).group ℍ :=
  source_lift_free (B).surface (m)

/-- The original descriptor equality also identifies the actual chosen
lift in each chamber of the original native cut. -/
theorem original_window_native_chamber_lifts_of_tuple_eq
    (β : Fin n ≃ ParabolicCuspClass (m).group)
    {W : ℝ} (ω : Window (B) r W)
    (κ : Fin r → Classes.Primitive (m).group)
    (hκ : nativeTuple (B) hComplete (m) ω = κ)
    (hi : Injective κ)
    (hs : ∀ i, InjOn (OrbitSurface.projection (m).group ∘ (Classes.representative (m).group (κ i)).axis)
      (Ico 0 (Classes.length (m).group (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace (m).group (κ i)) (Classes.trace (m).group (κ j))) :
    let C := descriptor (B) hComplete (m) β ω
    let C' := cutData (m).group κ hi hs hd hArea β
    let J := componentEquiv (m).group κ hi hs hd hArea β
    ∃ hD : C = C', ∀ c : Fin C.components,
      componentPoint (B) hComplete (m) (nativeTuple (B) hComplete (m) ω)
          (nativeTuple_injective (B) hComplete (m) ω)
          (nativeTuple_simple (B) hComplete (m) ω) (nativeTuple_disjoint (B) hComplete (m) ω) β c =
        GlobalFactory.lift (m).group (orderedCut (m).group κ)
          (J.symm ((finCongr (congrArg MulticurveCutData.components hD)) c)) := by
  subst κ
  exact ⟨rfl,fun _ => rfl⟩

end WP.V5.GenuineChildCut
