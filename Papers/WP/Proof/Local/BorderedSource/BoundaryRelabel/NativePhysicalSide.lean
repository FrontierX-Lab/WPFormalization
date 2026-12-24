import Papers.WP.Proof.Local.WeilPetersson.GeodesicCut
import Papers.WP.Proof.Local.ActualNativeCutFibre.Effective
import Papers.WP.Proof.Geometry.ActualCutFillingNonsimple.NestedCuts

/-! The native fine stabilizer enters the exact PSL side subgroup used
by the physical twist relation on the same original cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Function
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1.CoherentLift WP.V5.CutFillingNonsimple
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
/-- The SL representative and original PSL axis remove exactly the
same points of the actual covering plane. -/
theorem singleton_native_cut_open_eq_physical (a : PSLAxis Γ)
    (c : Classes.Primitive l.group)
    (hc : Classes.trace l.group c = π '' range a.axis) :
    cutOpen l.group {c} = cutComplement a := by
  have hTrace : cutTrace l.group {c} = Classes.trace l.group c := by
    classical
    ext p
    simp [cutTrace]
  have hWall : upstairsCut l.group {c} = translatedWalls a := by
    ext x
    change π x ∈ cutTrace l.group {c} ↔ _
    rw [hTrace,hc]
    constructor
    · rintro ⟨y,hy,hxy⟩
      obtain ⟨g,hg⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff l.group y x).mp hxy
      refine mem_iUnion.mpr ⟨l.equivalence g,y,hy,?_⟩
      exact (lift_action (Deck Γ) l g y).trans hg
    · intro hx
      obtain ⟨g,y,hy,hg⟩ := mem_iUnion.mp hx
      let b := l.equivalence.symm g
      have hAct : (b : SL(2, ℝ)) • y = x := by
        have he := lift_action (Deck Γ) l b y
        rw [l.equivalence.apply_symm_apply] at he
        exact he.symm.trans hg
      refine ⟨y,hy,?_⟩
      exact (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff l.group y x).mpr ⟨b,hAct⟩
  exact congrArg (fun s : Set ℍ => sᶜ) hWall

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
/-- The actual singleton SL chamber based at a point is precisely the
original PSL chamber used by the corresponding physical twist. -/
theorem singleton_native_chamber_eq_physical_side (a : PSLAxis Γ)
    (c : Classes.Primitive l.group) (hc : Classes.trace l.group c = π '' range a.axis)
    (v : CutComponent a) (z : ℍ) (hz : z ∈ componentRegion a v) :
    cutComponent l.group {c} z = componentRegion a v := by
  obtain ⟨x,hx,rfl⟩ := hz
  have hOpen := singleton_native_cut_open_eq_physical Γ l a c hc
  change connectedComponentIn (cutOpen l.group {c}) x.val = _
  rw [hOpen,connectedComponentIn_eq_image x.property]
  ext y
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,(ConnectedComponents.coe_eq_coe'.mpr hw).trans hx,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,ConnectedComponents.coe_eq_coe'.mp (hw.trans hx.symm),rfl⟩

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
/-- A word in the actual fine chamber stabilizer belongs to the
original PSL physical side stabilizer after including the same deck word. -/
theorem fine_native_stabilizer_mem_physical_side (a : PSLAxis Γ)
    (F : Finset (Classes.Primitive l.group)) (c : Classes.Primitive l.group)
    (hcF : c ∈ F) (hc : Classes.trace l.group c = π '' range a.axis)
    (v : CutComponent a) (z : ℍ) (hz : z ∈ componentRegion a v)
    (hOpen : z ∈ cutOpen l.group F) (g : l.group)
    (hg : g ∈ pieceStabilizer l.group F z) :
    l.equivalence g ∈ componentStabilizer a v := by
  have hSub : ({c} : Finset (Classes.Primitive l.group)) ⊆ F := Finset.singleton_subset_iff.mpr hcF
  have hG := actual_stabilizer_mono l.group hSub z hOpen hg
  have hChamber := singleton_native_chamber_eq_physical_side Γ l a c hc v z hz
  change ((l.equivalence g : PSL2) • componentRegion a v) = componentRegion a v
  rw [← hChamber]
  have he : (l.equivalence g : PSL2) • cutComponent l.group {c} z =
      g • cutComponent l.group {c} z := by
    change (fun x : ℍ => (l.equivalence g : PSL2) • x) '' cutComponent l.group {c} z =
      (fun x : ℍ => g • x) '' cutComponent l.group {c} z
    congr 1
    funext x
    exact lift_action (Deck Γ) l g x
  rw [he]
  exact hG

#print axioms singleton_native_cut_open_eq_physical
#print axioms singleton_native_chamber_eq_physical_side
#print axioms fine_native_stabilizer_mem_physical_side

end WP.V5.BoundaryRelabelProposal
