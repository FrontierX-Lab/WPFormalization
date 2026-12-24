import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphSeamIncidence
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawIncidence
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence

/-! Each physical half-edge of a prescribed original graph has its own
native boundary component on the corresponding actual cut chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.Local.CutTree GraphSeam
open WP.V5.ActualCutFibre WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut

variable {n r : ℕ} {D : MulticurveCutData n r}
  {Rᵥ : Fin D.components → CofiniteSurfaceGroup}
  {Pᵥ : ∀ c, PeripheralSystem (Rᵥ c).val (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, BorderedWP.MarkedRepresentation (Pᵥ c) (D.boundaryLengths x.val c)}
  {τ : Fin r → ℝ}

variable (F : ReferencePantsGraphFrames D x Pᵥ ρ τ) (q : Fin D.components → PSL2)

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (cut : Fin r → PSLAxis Γ)
  (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
  (hAxis : ∀ e, range (cut e).axis = F.placedAxis q (e, 1))
  (C : Fin D.components → Vertex Γ cut)
  (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
  (hGroup : ∀ i, Deck (componentSurface Γ cut (C i)) = (F.nativeAlgebra q).group i)

local notation "κ" => prescribedNativeTuple Γ l cut
local notation "K" => orderedCut l.group κ
local notation "Sides[" i "]" => {s : Fin r × Fin 2 // D.edgeVertex s = i}

set_option maxHeartbeats 1050000 in
-- Lift the prescribed seam and identify its dependent native chamber label.
include hDeck hAxis hCh hGroup in
/-- On every actual closed seam chamber, physical half-edge labels inject
into the genuine individual boundary components. Each selected original
lift is exactly the prescribed framed physical axis, as a whole set. -/
theorem original_prescribed_native_side_lifts_with_classes
    (hi : Function.Injective κ)
    (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
      (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ e f, e ≠ f → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ f)))
    (c : Fin D.components) (z : ℍ) (hz : z ∈ componentRegion Γ cut (C c)) :
    ∃ ι : Sides[c] → BoundaryCutLift l.group K z,
      Function.Injective (fun s => boundaryCutLiftComponent l.group K z (ι s)) ∧
      (∀ s, axisLift l.group (ι s).val.1.val (ι s).val.2 = F.placedAxis q s.val) ∧
      ∀ s, (ι s).val.1.val = κ s.val.1 := by
  have hZ := prescribedNativeTuple_chamber_eq Γ l cut (C c) hz
  have hzK : z ∈ FiniteCut.cutOpen l.group K := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz.1
  let Hs := orderedCut_simple l.group κ hs
  let Hd := orderedCut_disjoint l.group κ hd
  have hSide (s : Sides[c]) : ∃ a : l.group,
      axisLift l.group (κ s.val.1) a = F.placedAxis q s.val := by
    obtain ⟨e,j⟩ := s.val
    obtain ⟨a,ha⟩ := prescribedNativeTuple_lift_range Γ l cut e
    obtain ⟨g,hg⟩ := F.placedAxis_eq_parent_cut_lift q Γ cut hDeck hAxis e j
    let d := l.equivalence.symm g
    have hAct : (fun x : ℍ => (g : PSL2) • x) = fun x => d • x := by
      funext x
      have h := WP.V5.Stage1.CoherentLift.lift_action (Deck Γ) l d x
      rw [show l.equivalence d = g from l.equivalence.apply_symm_apply g] at h
      exact h
    refine ⟨d*a,?_⟩
    rw [← axisLift_translate,ha,← hAct,← hg]
  choose a ha using hSide
  let ι (s : Sides[c]) : BoundaryCutLift l.group K z :=
    ⟨(orderedCutEquiv l.group κ hi s.val.1,a s),by
      change axisLift l.group (κ s.val.1) (a s) ⊆
        frontier (closure (FiniteCut.cutComponent l.group K z))
      rw [ha,hZ]
      simpa only [s.property] using (F.placedAxis_subset_chamber_frontiers q Γ cut C hCh s.val).2⟩
  refine ⟨ι,?_,ha,fun _ => rfl⟩
  intro s t hST
  have hSig := signature_eq_of_component l.group K Hs Hd z hzK (ι s) (ι t) hST
  have he : s.val.1 = t.val.1 :=
    (orderedCutEquiv l.group κ hi).injective (congrArg Prod.fst hSig)
  have hb : cutLiftSide l.group z (κ s.val.1) (a s) =
      cutLiftSide l.group z (κ s.val.1) (a t) := by
    have h := congrArg Prod.snd hSig
    change cutLiftSide l.group z (κ s.val.1) (a s) =
      cutLiftSide l.group z (κ t.val.1) (a t) at h
    rw [← he] at h
    exact h
  have hS : axisLift l.group (κ s.val.1) (a s) ⊆ frontier (pieceDomain l.group K z) :=
    (ι s).property
  have hT : axisLift l.group (κ s.val.1) (a t) ⊆ frontier (pieceDomain l.group K z) := by
    rw [he]
    exact (ι t).property
  let d := a t * (a s)⁻¹
  have hdK : d ∈ pieceStabilizer l.group K z :=
    cutLift_same_side_mem_pieceStabilizer l.group K Hs Hd z hzK (κ s.val.1)
      (orderedCutEquiv l.group κ hi s.val.1).property (a s) (a t) hS hT hb
  let g := l.equivalence d
  have hg : (g : PSL2) ∈ Deck (cutSurface Γ l K z) :=
    Subgroup.mem_map.mpr ⟨g,(cutStabilizer_mem Γ l K z d).mpr hdK,rfl⟩
  rw [prescribedNativeTuple_cutSurface_group Γ l cut (C c) hz,hGroup c] at hg
  have hgs : (g : PSL2) ∈ (F.nativeAlgebra q).group (D.edgeVertex s.val) := by
    simpa only [s.property] using hg
  obtain ⟨p,hP⟩ : (F.placedAxis q s.val).Nonempty := by
    rw [← ha]
    exact ⟨cutLiftAxis l.group (κ s.val.1) (a s) 0,
      (mem_axisLift l.group _ _ _).mpr ⟨0,rfl⟩⟩
  have hGP : (g : PSL2) • p ∈ F.placedAxis q t.val := by
    have hA : d • p ∈ (fun x : ℍ => d • x) '' axisLift l.group (κ s.val.1) (a s) :=
      ⟨p,(ha s).symm ▸ hP,rfl⟩
    rw [axisLift_translate,show d * a s = a t by dsimp only [d]; group,he,ha] at hA
    exact (WP.V5.Stage1.CoherentLift.lift_action (Deck Γ) l d p).symm ▸ hA
  exact Subtype.ext
    (F.placedAxis_hit_by_vertex q (s.property.trans t.property.symm) ⟨g,hgs⟩ hP hGP).1

include hDeck hAxis hCh hGroup in
/-- The actual placed axes give distinct original intrinsic boundary components. -/
theorem original_prescribed_native_side_lifts
    (hi : Function.Injective κ)
    (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
      (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ e f, e ≠ f → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ f)))
    (c : Fin D.components) (z : ℍ) (hz : z ∈ componentRegion Γ cut (C c)) :
    ∃ ι : Sides[c] → BoundaryCutLift l.group K z,
      Function.Injective (fun s => boundaryCutLiftComponent l.group K z (ι s)) ∧
      ∀ s, axisLift l.group (ι s).val.1.val (ι s).val.2 = F.placedAxis q s.val := by
  obtain ⟨ι,hι,hAxis,_⟩ := F.original_prescribed_native_side_lifts_with_classes
    q Γ l cut hDeck hAxis C hCh hGroup hi hs hd c z hz
  exact ⟨ι,hι,hAxis⟩

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
