import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutFrickeRoot
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalOffFrickeRootFibre

/-! A rooted native cap is counted by its actual original labelled cut
with the same Fricke mask and interior point. -/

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
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel
open WP.V5.Local.WindowGroup WP.V5.RawFibre WP.V5.Stage1.TrueCutRecording WP.V5.GenuineChildCut
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.RandomGeometry WP.V5.Stage1.PositivePlanar

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) {g n j : ℕ} (hs : WP.Stable g n) (hg : 2 ≤ g) (L : ℝ)
  {Q : CofiniteSurfaceGroup} {k : ℕ} (R : PeripheralSystem Q.val k)
  {Z : Set (Fin k)} (σ : Set (TotalModuli R Z))

local notation "β" => sourceCuspEquiv W g n hs
local notation "B₀" X => A.model g n X
local notation "Γ₀" X => SB.group g n hs X
local notation "l₀" X => WP.V5.Stage1.CoherentLift.chosenSourceLift (BorderedGeometry.surface (B₀ X))
local instance (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (l₀ X).group :=
  WP.V5.Stage1.CoherentLift.source_lift_discrete (B₀ X).surface (l₀ X)
local instance (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (l₀ X).group ℍ :=
  WP.V5.Stage1.CoherentLift.source_lift_free (B₀ X).surface (l₀ X)
local notation "D[" f "]" => generalPlanarStarCut g n 1 (fun _ => j+2) f
local notation "stD[" f "]" => generalPlanarStarCut_stable g n 1 (fun _ => j+2) f hg (fun _ => by omega)
local notation "cap" => Fin.succ (0 : Fin 1)
local notation "test[" f "]" => cutOffIntrinsicFrickeScreen R σ W S D[f] stD[f] cap

include hg in
private theorem one_star_only_planar (f : PlanarLabelBlocks n 1 (fun _ => j+2))
    (i : Fin (D[f]).components) (hi : (D[f]).genus i = 0) : i = cap := by
  have hBound : i.val < 2 := i.isLt
  apply Fin.eq_of_val_eq
  change i.val = 1
  have hneq : i.val ≠ 0 := by
    intro hzero
    have hEq : i = (0 : Fin 2) := Fin.eq_of_val_eq hzero
    rw [hEq] at hi
    change g = 0 at hi
    omega
  exact Nat.le_antisymm (by omega : i.val ≤ 1) (by omega : 1 ≤ i.val)

/-- Exact Fricke readout for the cap containing an actual root. Distinct
native waist classes retain distinct physical windows. -/
theorem actual_wp_rooted_cap_offFricke_readout
    (F : ∀ (f : PlanarLabelBlocks n 1 (fun _ => j+2)) (p : ActualPoint A hc β D[f] L),
      PieceTuple (G:=G) D[f] (actualLengths A hc β D[f] L p).val)
    (hF : ∀ (f : PlanarLabelBlocks n 1 (fun _ => j+2)) (p : ActualPoint A hc β D[f] L),
      ∃ e : MulticurveCutData.Isomorphism (actualDescriptor A hc β D[f] L p) D[f],
        test[f] (decode A hc β D[f] L W S stD[f] (F f) p) =
          physicalOffIntrinsicFrickeScreen R σ
            (actualPiece A hc β D[f] L p (e.vertexEquiv.symm cap)).model.surface)
    (X : G.Moduli g n (fun _ => 0))
    (a : NativeAxialPrimitive (Γ₀ X)) (z : ℍ) (hz : z ∉ translatedAxis (Γ₀ X) a.val)
    (hSimple : hasSimpleWaistTrace (Γ₀ X) a.val) (hL : pslWaistLength a.val ≤ L)
    (hArea : waistOpenSideArea (Γ₀ X) a.val z = ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)))
    (hC : let p : WaistSideRoot := ⟨(((Γ₀ X),a.val),z),a.property.1.1,a.property.2,hz⟩
      hasAtLeastCuspClasses (waistSideGroup p) (j+2) ∧
        ¬ hasAtLeastCuspClasses (waistSideGroup p) (j+3)) :
    let p : WaistSideRoot := ⟨((Γ₀ X,a.val),z),a.property.1.1,a.property.2,hz⟩
    ∃ (f : PlanarLabelBlocks n 1 (fun _ => j+2))
        (ω : Window (B₀ X) 1 L)
        (hShape : Nonempty (MulticurveCutData.Isomorphism
          (descriptor (B₀ X) (hc g n X) (l₀ X) (β X) ω) D[f])),
      nativeTuple (B₀ X) (hc g n X) (l₀ X) ω 0 = nativeAxialClass (Γ₀ X) (l₀ X) a ∧
      projection (Γ₀ X) z ∈ originalOneWaistInside hc hs L W j X ω ∧
      test[f] (decode A hc β D[f] L W S stD[f] (F f) ⟨X,ω,hShape⟩) =
        (if groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p) then 0 else 1) := by
  dsimp only
  let p : WaistSideRoot := ⟨((Γ₀ X,a.val),z),a.property.1.1,a.property.2,hz⟩
  obtain ⟨⟨ω,hP⟩,hω,hRoot⟩ := original_wp_cap_mem_planar_fibre A hc W hs X
    a z hz hSimple j L hL hArea hC
  obtain ⟨f,hShape,_⟩ := actual_planar_waist_unique_star_label hg hc W hs L X ω hP
  refine ⟨f,ω,hShape,hω,?_,?_⟩
  · unfold originalOneWaistInside
    have hPlanar : planarClass (j + 2)
        (descriptor (B₀ X) (hc g n X) (l₀ X) (β X) ω) := hP
    rw [dif_pos hPlanar]
    exact hRoot
  let t : ActualPoint A hc β D[f] L := ⟨X,ω,hShape⟩
  obtain ⟨e,he⟩ := hF f t
  obtain ⟨i,hi,_,hRead⟩ := actual_original_cut_mask_at_planar_root A hc W hs X R σ
    a z hz hSimple j hArea hC ω hω
  have hGenus : (D[f]).genus (e.vertexEquiv i) = 0 := (e.genus_eq i).trans hi
  have hIndex : e.vertexEquiv.symm cap = i :=
    (e.vertexEquiv.symm_apply_eq.mpr (one_star_only_planar hg f (e.vertexEquiv i) hGenus).symm)
  change test[f] (decode A hc β D[f] L W S stD[f] (F f) t) = _
  rw [he,hIndex]
  exact hRead

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
