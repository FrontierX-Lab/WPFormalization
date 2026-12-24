import Papers.WP.Proof.Local.GenuineCutModuli.OriginalInheritedSiblingCut
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeChamberRegion
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualChamberSpectatorTwist

/-! A retained or sibling physical cuff is a spectator on the original
child marked readout, at its literal complete deck subgroup. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.Statements WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CosetUnfolding
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Local.BorderedSource
open WP.V5.Local.FilledComponent (componentRegion_preconnected)
open WP.V5.Local.WordMinimum WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicModel.FiniteCut (ambientComponentImage)
open WP.Geometry.HyperbolicCusps

variable (R : CofiniteSurfaceGroup) {g n k : ℕ} (P : PeripheralSystem R.val n)
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (E : ReferencePants R P g) (ι : Fin k ↪ Fin (pantsDimension g n))

local notation "Γ" => R.val
local notation "F" => actualReferencePantsCut R l P E
local notation "κ" => (F).classes ∘ ι
local notation "hi" => (F).injective.comp ι.injective
local notation "hs" => fun i : Fin k => (F).simple (ι i)
local notation "hd" => fun (i j : Fin k) h => (F).disjoint (ι i) (ι j) (ι.injective.ne h)
local notation "hf" => actual_reference_native_finite_area R l
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "K" => orderedCut l.group κ
local notation "z" c:max => FiniteCut.GlobalFactory.lift l.group K ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "V" c:max => originalNativeRegluingChamber R l P κ hi hs hd hf c
local notation "U" c:max => CutTree.componentRegion Γ a (V c)
local notation "G" c:max => componentSurface Γ a (V c)
local notation "J" c:max => Subgroup.inclusion (subgroupPSL_le Γ (CutTree.componentStabilizer Γ a (V c)))

private theorem physical_single_cuff_open_is_native (i : Fin (pantsDimension g n)) :
    CutTree.cutOpen Γ (fun _ : Fin 1 => E.axis i) = FiniteCut.cutOpen l.group {(F).classes i} := by
  classical
  have hClass : prescribedNativeTuple Γ l (fun _ : Fin 1 => E.axis i) =
      (fun _ : Fin 1 => (F).classes i) := by
    funext j
    change Classes.classOf l.group (nativePrimitiveAxis Γ l (E.axis i)) = (F).classes i
    rw [(F).class_eq]
    apply (Classes.class_eq_iff l.group _ _).mpr
    refine ⟨1,Or.inl ?_⟩
    simp only [one_mul,inv_one,mul_one]
    rfl
  have hOpen := prescribedNativeTuple_cutOpen Γ l (fun _ : Fin 1 => E.axis i)
  rw [hClass] at hOpen
  have hCut : orderedCut l.group (fun _ : Fin 1 => (F).classes i) = {(F).classes i} := by
    ext j
    simp [orderedCut]
  rw [hCut] at hOpen
  exact hOpen.symm

/-- The original native chamber has no points on a retained cut or on
any actual fine cuff assigned to a distinct original child. -/
theorem original_native_chamber_away_from_spectator (c : Fin (D).components) (i : Fin (pantsDimension g n))
    (hSpectator : i ∈ range ι ∨ ∃ d : Fin (D).components, c ≠ d ∧
      Classes.trace l.group ((F).classes i) ⊆ ambientComponentImage l.group K (z d)) :
    U c ⊆ FN.cutComplement (E.axis i) := by
  rw [←singleton_physical_cutOpen Γ (E.axis i),physical_single_cuff_open_is_native R P l E]
  rcases hSpectator with ⟨j,rfl⟩ | ⟨d,hdiff,hTrace⟩
  · rintro x ⟨hCoarse, _⟩
    change WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group x ∉ FiniteCut.cutTrace l.group {(F).classes (ι j)}
    intro h
    obtain ⟨b,hb,hb'⟩ := h
    have hClass : b = (F).classes (ι j) := Finset.mem_singleton.mp hb
    subst b
    have hNative := prescribedNativeTuple_cutOpen Γ l a
    rw [prescribedNativeTuple_nativeReferencePSLAxis Γ l κ] at hNative
    have hxOpen : x ∈ FiniteCut.cutOpen l.group K := hNative.symm ▸ hCoarse
    exact hxOpen ⟨(F).classes (ι j),(orderedCutEquiv l.group κ hi j).property,hb'⟩
  · rw [original_native_regluing_chamber_region R l P κ hi hs hd hf c]
    exact original_sibling_fine_cut_avoids_coarse_chamber l.group κ hi hs hd hf β c d hdiff _ hTrace

/-- The original stock restriction through this complete child group is
unchanged as a marked point by its actual spectator physical twist. -/
theorem original_native_chamber_spectator_preserves_marked_readout
    (c : Fin (D).components) (i : Fin (pantsDimension g n))
    (hSpectator : i ∈ range ι ∨ ∃ d : Fin (D).components, c ≠ d ∧
      Classes.trace l.group ((F).classes i) ⊆ ambientComponentImage l.group K (z d))
    {S : CofiniteSurfaceGroup} (f : Deck S.val ≃* Deck (G c))
    {m : ℕ} {Q : PeripheralSystem S.val m} {L : Fin n → ℝ} {L' : Fin m → ℝ}
    (ρ τ : BorderedWP.MarkedRepresentation P L) (u v : BorderedWP.MarkedRepresentation Q L')
    (hu : u.val = restrictMarkedHolonomy ((J c).comp f.toMonoidHom) ρ.val)
    (hv : v.val = restrictMarkedHolonomy ((J c).comp f.toMonoidHom) τ.val)
    (t : ℝ) (hTw : BorderedWP.PhysicalTwistRelation E i ρ τ t) :
    BorderedWP.toMarkedClass u = BorderedWP.toMarkedClass v := by
  let j := (J c).comp f.toMonoidHom
  have hAway := original_native_chamber_away_from_spectator R P l E ι c i hSpectator
  have hInv (d : Deck S.val) (x : ℍ) (hx : x ∈ U c) : (j d : PSL2) • x ∈ U c := by
    have hFixed : j d • V c = V c := by
      obtain ⟨u,hu,he⟩ := (f d).property
      have hU : u = j d := Subtype.ext he
      exact hU ▸ hu
    change CutTree.componentAction Γ a (j d) (V c) = V c at hFixed
    rw [←hFixed,CutTree.componentRegion_move]
    exact mem_image_of_mem _ hx
  have h := original_marked_chamber_spectator_twist_conjugate_of_containment E i j (U c)
    (componentRegion_preconnected Γ a (V c)) (componentRegion_nonempty Γ a (V c)) hAway hInv ρ τ t hTw
  exact Quot.sound (by simpa only [hu,hv] using h)

end WP.V5.GenuineChildCut
