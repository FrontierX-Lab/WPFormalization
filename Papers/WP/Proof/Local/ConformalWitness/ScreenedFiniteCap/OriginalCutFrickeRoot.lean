import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutFrickeCore
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalFrickePlanarCut
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.NativeMixedCap

/-! Read the omitted Fricke mark on the original planar child containing
an actual root, with the same physical waist as the native root test. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set
open scoped Classical UpperHalfPlane MatrixGroups ENNReal
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.WordGraphBorel
open WP.V5.RawFibre WP.V5.Local.WindowGroup WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.NativeQuotient
open WP.V5.ActualCutFibre WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.Critical.CutGraphData
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

local notation "π" => OrbitSurface.projection

private theorem deck_conj_of_native_group_map (Γ Δ : SurfaceGroup) (q : PSL2)
    (h : Γ.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.group) :
    IsometricDeckConjugacy Γ Δ (pslToIsometryHom q) := by
  change (Γ.val.group.map pslToIsometryHom).map
    (MulAut.conj (pslToIsometryHom q)).toMonoidHom = Δ.val.group.map pslToIsometryHom
  rw [← h,Subgroup.map_map,Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro a
  change pslToIsometryHom q * pslToIsometryHom a * (pslToIsometryHom q)⁻¹ =
    pslToIsometryHom (q * a * q⁻¹)
  simp only [map_mul,map_inv]

theorem actual_isometric_deck_conjugacy_of_psl (Γ Δ : SurfaceGroup) (q : PSL2)
    (h : Γ.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.group) :
    IsometricDeckConjugacy Γ Δ (pslToIsometryHom q) :=
  deck_conj_of_native_group_map Γ Δ q h

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB)
  {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "B₀" => A.model g n X
local notation "Γ₀" => SB.group g n hs X
local notation "l₀" => CoherentLift.chosenSourceLift (BorderedGeometry.surface B₀)
local instance : DiscreteTopology (l₀).group := CoherentLift.source_lift_discrete (B₀).surface l₀
local instance : IsCancelSMul (l₀).group ℍ := CoherentLift.source_lift_free (B₀).surface l₀
local notation "hc₀" => hc g n X
local notation "β₀" => sourceCuspEquiv W0 g n hs X

/-- Both the literal original component and its native complete holonomy
give exactly the same invariant Fricke test on a cap containing the root. -/
theorem actual_original_cut_mask_at_planar_root
    {Q : CofiniteSurfaceGroup} {k : ℕ} (R : PeripheralSystem Q.val k)
    {Z : Set (Fin k)} (σ : Set (TotalModuli R Z))
    (a : NativeAxialPrimitive Γ₀) (z : ℍ) (hz : z ∉ translatedAxis Γ₀ a.val)
    (hSimple : hasSimpleWaistTrace Γ₀ a.val) (j : ℕ)
    (hArea : waistOpenSideArea Γ₀ a.val z = ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)))
    (hC : let p : WaistSideRoot := ⟨((Γ₀,a.val),z), a.property.1.1, a.property.2, hz⟩
      hasAtLeastCuspClasses (waistSideGroup p) (j+2) ∧
        ¬ hasAtLeastCuspClasses (waistSideGroup p) (j+3))
    {L : ℝ} (ω : Window B₀ 1 L) (hω : nativeTuple B₀ hc₀ l₀ ω 0 = nativeAxialClass Γ₀ l₀ a) :
    let p : WaistSideRoot := ⟨((Γ₀,a.val),z), a.property.1.1, a.property.2, hz⟩
    let D := descriptor B₀ hc₀ l₀ β₀ ω
    ∃ i : Fin D.components, D.genus i = 0 ∧ cuspCount D i = j+2 ∧
      physicalOffIntrinsicFrickeScreen R σ (piece B₀ hc₀ l₀ β₀ ω i).model.surface =
        (if groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p) then 0 else 1) := by
  dsimp only
  let p : WaistSideRoot := ⟨((Γ₀,a.val),z), a.property.1.1,a.property.2,hz⟩
  let κ := nativeTuple B₀ hc₀ l₀ ω
  let hi := nativeTuple_injective B₀ hc₀ l₀ ω
  let hks := nativeTuple_simple B₀ hc₀ l₀ ω
  let hkd := nativeTuple_disjoint B₀ hc₀ l₀ ω
  let hf := CoherentLift.source_lift_finite_area (B₀).surface hc₀ l₀
  let F := MarkedCut.orderedCut (l₀).group κ
  have hF : F = rootedOriginalCut p l₀ a.property.1 :=
    orderedCut_eq_rootedOriginalCut p l₀ a.property.1 κ hω
  have hOpen : z ∈ cutOpen (l₀).group F := hF.symm ▸ rootedOriginalCut_mem_open p l₀ a.property.1
  let v := ConnectedComponents.mk (⟨π (l₀).group z,hOpen⟩ : GlobalFactory.complement (l₀).group F)
  let e := MarkedCut.componentEquiv (l₀).group κ hi hks hkd hf β₀
  let i := e v
  have hVertex := original_cut_root_planar_vertex p l₀ a.property.1 hSimple hf β₀ j hArea hC
    κ hi hks hkd hω hOpen
  refine ⟨i,hVertex.1,hVertex.2.1,?_⟩
  let y := GlobalFactory.lift (l₀).group F v
  let hy := GlobalFactory.lift_mem (l₀).group F v
  let hSF := MarkedCut.orderedCut_simple (l₀).group κ hks
  let hDF := MarkedCut.orderedCut_disjoint (l₀).group κ hkd
  have hMeet : π (l₀).group z ∈ ambientComponentImage (l₀).group F y := by
    change π (l₀).group z ∈ GlobalFactory.componentImage (l₀).group F v
    exact (GlobalFactory.componentImage_iff (l₀).group F v ⟨π (l₀).group z,hOpen⟩).mpr rfl
  obtain ⟨q,hq⟩ := actual_cutSurface_conjugate_of_same_projected_component Γ₀ l₀ F z hOpen y hMeet
  have hScreen := groupInIntrinsicFrickeScreen_isometric_iff R Z σ _ _ _
    (deck_conj_of_native_group_map _ _ q hq)
  have hGroup : cutSurface Γ₀ l₀ F z = waistSideGroup p := by
    rw [hF]
    exact actual_singleton_cutSurface_eq_waistSide p l₀ _ (nativeAxialClass_trace Γ₀ l₀ a)
  have hDeck : (piece B₀ hc₀ l₀ β₀ ω i).model.surface.Γ =
      (cutSurface Γ₀ l₀ F y).val.group.map pslToIsometryHom := by
    change (GlobalFactory.piece (l₀).group F hf hSF hDF (e.symm i)).model.surface.Γ = _
    rw [show e.symm i = v from e.symm_apply_apply v]
    exact finiteCutQuotientSurface_deck_eq_native Γ₀ l₀ F y hf hSF hDF hy
  change physicalOffIntrinsicFrickeScreen R σ (piece B₀ hc₀ l₀ β₀ ω i).model.surface =
    (if groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p) then 0 else 1)
  rw [physicalOffIntrinsicFrickeScreen_of_deck R σ _ _ hDeck,←hGroup,hScreen]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
