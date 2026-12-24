import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMarkedCuspVertex
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeReferenceAxes
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedChamberPhysicalSide
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawSideCatalog

/-! The physical reversal of an original ordered cut curve determines the
original marked half-side label after transport on the genuine cut tree. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Stage1.DisjointCarriers
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial Uniqueness
open WP.Geometry.HyperbolicModel.FiniteCut FiniteCut.MarkedCut FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {m : ℕ} (cut : Fin m → PSLAxis Γ) (hs : IsSimpleCut Γ cut)
local notation "κ" => prescribedNativeTuple Γ l cut
local notation "U" => orderedCut l.group κ
local notation "hTuple" => prescribedNativeTuple_simple_disjoint Γ l cut hs

omit [DiscreteTopology l.group] in
private theorem primitive_native_axisLift_eq_ordered
    (i : Fin m) (hChosen : cut i = nativeReferencePSLAxis Γ l (κ i)) (d : l.group) :
    axisLift l.group (κ i) d = (orderedLiftedWall Γ cut i (l.equivalence d)).val := by
  change (fun z : ℍ => (d : SL(2,ℝ)) • z) '' range (Classes.representative l.group (κ i)).axis =
    (fun z : ℍ => (l.equivalence d : PSL2) • z) '' range (cut i).axis
  exact congrArg₂ (fun (f : ℍ → ℍ) (s : Set ℍ) => f '' s)
    (funext fun z => (lift_action Γ l d z).symm) (congrArg (fun c : PSLAxis Γ => range c.axis) hChosen).symm

omit [DiscreteTopology l.group] in
private theorem primitive_native_lift_frame (i : Fin m)
    (hChosen : cut i = nativeReferencePSLAxis Γ l (κ i)) (d : l.group) :
    (orderedLiftedWall Γ cut i (l.equivalence d)).val = range (conjugateAxis (liftFrame l.group (κ i) d)) ∧
    ∀ z : ℍ, ((l.equivalence d*(cut i).deck*(l.equivalence d)⁻¹ : Deck Γ) : PSL2) •
      (liftFrame l.group (κ i) d • z) = liftFrame l.group (κ i) d • (diagonal (cut i).period • z) := by
  constructor
  · rw [← primitive_native_axisLift_eq_ordered Γ l cut i hChosen d,axisLift_eq_normalized]
  · intro z
    have h := (nativeReferencePSLAxis_lift_frame Γ l (κ i) d).2 z
    rw [hChosen]
    exact h

private theorem frontier_piece_eq_original_chamber (c : Vertex Γ cut) (z : ℍ)
    (hz : z ∈ componentRegion Γ cut c) :
    frontier (pieceDomain l.group U z) = frontier (componentRegion Γ cut c) := by
  let hz' := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz.1
  rw [frontier,frontier,(pieceDomain_closed l.group U z).closure_eq,
    pieceDomain_interior_eq_component l.group U z hz',
    (componentRegion_isOpen Γ cut c).interior_eq, pieceDomain,
    prescribedNativeTuple_chamber_eq Γ l cut c hz]

private theorem frame_re_nonzero_of_chamber (L : LiftedWall Γ cut) (P : SL(2,ℝ))
    (hP : L.val = range (conjugateAxis P)) (c : Vertex Γ cut)
    (z : ℍ) (hz : z ∈ componentRegion Γ cut c) : (P⁻¹ • z).re ≠ 0 := by
  intro h0
  obtain ⟨t,ht⟩ := (mem_range_axis_iff (P⁻¹ • z)).mpr h0
  have hEq := congrArg (P • ·) ht
  have hMem : z ∈ L.val := by
    rw [hP]
    exact ⟨t,by simpa only [conjugateAxis,smul_inv_smul] using hEq⟩
  exact ((mem_cutOpen_iff_wallValue Γ cut z).mp hz.1 L) ((wallValue_eq_zero_iff Γ cut L z).mpr hMem)

omit [DiscreteTopology l.group] in
include hs in
private theorem exists_original_native_chamber_shore (i : Fin m)
    (hChosen : cut i = nativeReferencePSLAxis Γ l (κ i)) (d : l.group) (s : Bool) :
    ∃ c : Vertex Γ cut, ∃ z : ℍ,
      z ∈ componentRegion Γ cut c ∧
      (orderedLiftedWall Γ cut i (l.equivalence d)).val ⊆ frontier (componentRegion Γ cut c) ∧
      cutLiftSide l.group z (κ i) d = s := by
  let L := orderedLiftedWall Γ cut i (l.equivalence d)
  let P := liftFrame l.group (κ i) d
  have hP := (primitive_native_lift_frame Γ l cut i hChosen d).1
  obtain ⟨a,ha,hA⟩ := exists_wallValue_frame_sign Γ cut hs L P hP
  obtain ⟨c,hInc,hPos⟩ := exists_chamber_with_positiveChamber_iff Γ cut hs L
    (if s then a = -1 else a = 1)
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ cut c
  refine ⟨c,z,hz,hInc,?_⟩
  have hR := frame_re_nonzero_of_chamber Γ cut L P hP c z hz
  have hLocal : positiveChamber Γ cut L c ↔ (0 < wallValue Γ cut L z) := by
    refine ⟨?_,fun h => ⟨z,hz,h⟩⟩
    rintro ⟨w,hw,h⟩
    exact (same_wall_sign_of_component Γ cut L c hw hz).mp h
  have hEval := (hA z).symm.trans (hLocal.symm.trans hPos)
  have hCut : cutLiftSide l.group z (κ i) d = decide ((P⁻¹ • z).re < 0) := by
    apply decide_eq_decide.mpr
    exact boundaryAffine_neg_iff P z
  rw [hCut]
  cases s
  · apply decide_eq_false_iff_not.mpr
    rcases ha with h | h
    · have hpos : 0 < (P⁻¹ • z).re := by simpa only [h,one_mul,Bool.false_eq_true,ite_false] using hEval.mpr (by simp [h])
      exact hpos.not_gt
    · intro hn
      have hpos : 0 < a*(P⁻¹ • z).re := by simpa only [h,neg_one_mul,neg_pos] using hn
      have hneq : ¬ (a = 1) := by norm_num [h]
      exact hneq (hEval.mp hpos)
  · apply decide_eq_true_eq.mpr
    rcases ha with h | h
    · have hneq : ¬ (a = -1) := by norm_num [h]
      have hn : ¬ 0 < (P⁻¹ • z).re := by
        rw [← one_mul (P⁻¹ • z).re,← h]
        exact fun hp => hneq (hEval.mp hp)
      exact lt_of_le_of_ne (le_of_not_gt hn) hR
    · have hp : 0 < a*(P⁻¹ • z).re := hEval.mpr (by simp [h])
      simpa only [h,neg_one_mul,neg_pos] using hp

/-- The literal signed physical half-edge incidence of the original
native cut descriptor is preserved with its prescribed reversal bit. -/
theorem originalNativeMarkedVertexEquiv_sideVertex
    (hArea : area Γ univ ≠ ⊤) (i₀ : Fin m)
    (f : MulAut (Deck Γ)) (δ : Fin m → Deck Γ) (ε : Fin m → Bool)
    (hf : ∀ i, f (cut i).deck = δ i * (if ε i then (cut i).deck⁻¹ else (cut i).deck) * (δ i)⁻¹)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z)
    (σ : LiftedWall Γ cut → Bool)
    (hW : ∀ L M : LiftedWall Γ cut, L ≠ M →
      (positiveOtherWall Γ cut (markedLiftedWallEquiv Γ cut hs f δ ε hf L)
          (markedLiftedWallEquiv Γ cut hs f δ ε hf M) ↔
        if σ L then ¬ positiveOtherWall Γ cut L M else positiveOtherWall Γ cut L M))
    (hE : ∀ (g : Deck Γ) (c : Vertex Γ cut),
      signedLiftedWallChamberEquiv Γ cut hs (exists_incident_lifted_wall Γ cut hs i₀)
        (markedLiftedWallEquiv Γ cut hs f δ ε hf) σ hW (componentAction Γ cut g c) =
      componentAction Γ cut (f g) (signedLiftedWallChamberEquiv Γ cut hs
        (exists_incident_lifted_wall Γ cut hs i₀) (markedLiftedWallEquiv Γ cut hs f δ ε hf) σ hW c))
    (i : Fin m) (hChosen : cut i = nativeReferencePSLAxis Γ l (κ i)) (j : Fin 2) :
    originalNativeMarkedVertexEquiv Γ l cut hs f _ hE
      (sideVertex l.group κ (hTuple).1 (hTuple).2.1 (hTuple).2.2 (i,j)) =
      sideVertex l.group κ (hTuple).1 (hTuple).2.1 (hTuple).2.2 (i,if ε i then j.rev else j) := by
  let W := markedLiftedWallEquiv Γ cut hs f δ ε hf
  let E := signedLiftedWallChamberEquiv Γ cut hs (exists_incident_lifted_wall Γ cut hs i₀) W σ hW
  let d : l.group := 1
  let u := l.equivalence d
  let d' := l.equivalence.symm (f u*δ i)
  let L := orderedLiftedWall Γ cut i u
  let P := liftFrame l.group (κ i) d
  let Q := liftFrame l.group (κ i) d'
  have hu : l.equivalence d' = f u*δ i := l.equivalence.apply_symm_apply _
  have hP := primitive_native_lift_frame Γ l cut i hChosen d
  have hQ := primitive_native_lift_frame Γ l cut i hChosen d'
  rw [hu] at hQ
  obtain ⟨c,x,hx,hInc,hSide⟩ := exists_original_native_chamber_shore Γ l cut hs i hChosen d (finTwoEquiv j)
  obtain ⟨y,hy⟩ := componentRegion_nonempty Γ cut (E c)
  have hInc' := signedLiftedWallChamberEquiv_frontier Γ cut hs (exists_incident_lifted_wall Γ cut hs i₀)
    W σ hW c L hInc
  rw [show W L = orderedLiftedWall Γ cut i (f u*δ i) from
    markedLiftedWallEquiv_ordered Γ cut hs f δ ε hf i u,← hu] at hInc'
  have hWPos := original_marked_chamber_physical_side Γ cut hs hArea i₀ f δ ε hf F hF hAct σ hW i u
    P Q hP.1 hQ.1 hP.2 hQ.2 c x hx y hy
  have hX : cutLiftSide l.group x (κ i) d = decide ((P⁻¹ • x).re < 0) := by
    apply decide_eq_decide.mpr
    exact boundaryAffine_neg_iff P x
  have hY : cutLiftSide l.group y (κ i) d' = decide ((Q⁻¹ • y).re < 0) := by
    apply decide_eq_decide.mpr
    exact boundaryAffine_neg_iff Q y
  have hB : cutLiftSide l.group y (κ i) d' = if ε i then !(finTwoEquiv j) else finTwoEquiv j := by
    rw [hY,← hSide,hX]
    cases he : ε i
    · simp only [he,Bool.false_eq_true,ite_false,one_mul] at hWPos ⊢
      apply decide_eq_decide.mpr
      rcases mul_pos_iff.mp hWPos with hh | hh
      · exact iff_of_false hh.2.not_gt hh.1.not_gt
      · exact iff_of_true hh.2 hh.1
    · simp only [he,ite_true,neg_mul,neg_pos,one_mul] at hWPos ⊢
      rcases mul_neg_iff.mp hWPos with hh | hh
      · simp [hh.1.not_gt,hh.2]
      · simp [hh.1,hh.2.not_gt]
  have hJ : finTwoEquiv.symm (cutLiftSide l.group y (κ i) d') = if ε i then j.rev else j := by
    rw [hB]
    cases he : ε i <;> fin_cases j <;> rfl
  let hx' := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hx.1
  let hy' := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hy.1
  have hOld := original_sideVertex_of_lift l.group κ (hTuple).1 (hTuple).2.1 (hTuple).2.2 i d x hx' (by
    rw [primitive_native_axisLift_eq_ordered Γ l cut i hChosen d,frontier_piece_eq_original_chamber Γ l cut c x hx]
    exact hInc)
  rw [hSide,finTwoEquiv.symm_apply_apply] at hOld
  have hNew := original_sideVertex_of_lift l.group κ (hTuple).1 (hTuple).2.1 (hTuple).2.2 i d' y hy' (by
    rw [primitive_native_axisLift_eq_ordered Γ l cut i hChosen d',frontier_piece_eq_original_chamber Γ l cut (E c) y hy]
    exact hInc')
  rw [hJ] at hNew
  rw [hOld,hNew]
  exact originalNativeMarkedVertexEquiv_factoryVertex Γ l cut hs f E hE c x y hx hy

end WP.V5.Local.CutTree
