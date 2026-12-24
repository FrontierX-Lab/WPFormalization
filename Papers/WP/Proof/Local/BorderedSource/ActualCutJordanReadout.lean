import Papers.WP.Proof.Local.BorderedSource.ReferenceJordanChart
import Papers.WP.Proof.Local.BorderedSource.MarkedPeripheralCutVertex
import Papers.WP.Proof.Local.BorderedSource.ReferenceRootCuff
import Papers.WP.Proof.Local.BorderedSource.SingletonJordanSide
import Mathlib.Topology.Separation.Connected

/-! Read the two shores of an arbitrary original physical cut in the same
filled reference chart, with the inherited cuff on the exterior shore. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CuspLabels WP.V5.Local.BasedCarrier
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicCusps WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Spectral (carrierBoundaryLengths)
open WP.Topology.PlanarJordanBridge

variable {R : CofiniteSurfaceGroup} {k : ℕ} (P : PeripheralSystem R.val (k+1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "Q" => FilledPoint l.group
local notation "e₀" => peripheralCuspClassEquiv R.val l P
local notation "root" => newPoint l.group (e₀ (Fin.last k))
local notation "T" => {p : Q // p ≠ root}

private theorem exists_old_point_in_unit_disk (D : T ≃ₜ ℂ) :
    ∃ x : Old, ‖D (oldInPlane P l x)‖ < 1 := by
  have hTwo : (ball (0 : ℂ) 1).Nontrivial := by
    refine ⟨0,by simp,((1/2 : ℝ) : ℂ),?_ ,?_⟩
    · norm_num [mem_ball,dist_zero_right,Complex.norm_real]
    · norm_num
  have hInfinite := (convex_ball (0 : ℂ) 1).isPreconnected.infinite_of_nontrivial hTwo
  have hFinite := finite_range (fun j : Fin k => D (labelInPlane P l j))
  have hWitness : (ball (0 : ℂ) 1 \ range (fun j : Fin k => D (labelInPlane P l j))).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro hz
    have hSub := sdiff_eq_empty.mp hz
    exact hInfinite (hFinite.subset hSub)
  obtain ⟨z,hz,hNot⟩ := hWitness
  have hx : z ∈ range (fun x : Old => D (oldInPlane P l x)) :=
    (reference_old_plane_range P l D).symm ▸ hNot
  obtain ⟨x,rfl⟩ := hx
  exact ⟨x,by simpa only [mem_ball,dist_zero_right] using hz⟩

/-- The bounded side of the literal pulled-back Jordan curve is the actual
component opposite the inherited cuff. This identifies each original
finite cusp without assuming a prescribed reference class or partition. -/
theorem marked_cut_jordan_shores_of_reference_chart
    {L : Fin 1 → ℝ} (hL : ∀ i, 0 < L i)
    (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L))
    (b : PSLAxis (BorderedWP.markedImage ρ))
    (hSimple : InjOn (projection (BorderedWP.markedImage ρ) ∘ b.axis) (Ico 0 b.period))
    (hAvoid : axisSet (markedReferenceDeckEquiv ρ (P.generator (Fin.last k)) : PSL2) ⊆
      cutOpen (BorderedWP.markedImage ρ) (fun _ : Fin 1 => b))
    (W : ℍ ≃ₜ ℍ) (hW : ∀ (d : Deck R.val) (z : ℍ),
      W (d • z) = markedReferenceDeckEquiv ρ d • W z)
    (D : T ≃ₜ ℂ)
    (hD : let Γ := BorderedWP.markedImage ρ
      let H := (liftHomeomorph R.val l).trans (markedOrbitHomeomorph (markedReferenceDeckEquiv ρ) W hW)
      ∀ t : unitInterval, D (oldInPlane P l (H.symm
        (projection Γ (b.axis (t.val * b.period))))) = (circleParam t.val).val) :
    let Γ := BorderedWP.markedImage ρ
    let cut : Fin 1 → PSLAxis Γ := fun _ => b
    let p := markedReferenceDeckEquiv ρ (P.generator (Fin.last k))
    ∃ (c : Vertex Γ cut) (r : CutPoint Γ cut),
      r.val ∈ axisSet (p : PSL2) ∧
      (∀ x : CutPoint Γ cut, x.val ∈ axisSet (p : PSL2) →
        downstairsComponent Γ cut (ConnectedComponents.mk x) =
          downstairsComponent Γ cut (ConnectedComponents.mk r)) ∧
      downstairsComponent Γ cut (ConnectedComponents.mk r) ≠ downstairsComponent Γ cut c ∧
      (∀ v : Vertex Γ cut, downstairsComponent Γ cut v ≠
          downstairsComponent Γ cut (ConnectedComponents.mk r) →
        downstairsComponent Γ cut v = downstairsComponent Γ cut c) ∧
      ∀ j : Fin k, ‖D (labelInPlane P l j)‖ < 1 ↔
        downstairsComponent Γ cut (cuspVertex Γ cut (markedCuspPeripherals hL ρ) j) =
          downstairsComponent Γ cut c := by
  classical
  dsimp only
  let Γ := BorderedWP.markedImage ρ
  let e := markedReferenceDeckEquiv ρ
  let P₀ := markedCuspPeripherals hL ρ
  let p := e (P.generator (Fin.last k))
  let H := (liftHomeomorph R.val l).trans (markedOrbitHomeomorph e W hW)
  let coord (x : OrbitSurface Γ) : ℂ := D (oldInPlane P l (H.symm x))
  let cut : Fin 1 → PSLAxis Γ := fun _ => b
  have hCut : IsSimpleCut Γ cut :=
    ⟨fun _ => hSimple,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have hCoord : Continuous coord := D.continuous.comp ((continuous_oldInPlane P l).comp H.symm.continuous)
  have hCoordInj : Function.Injective coord := by
    intro x y he
    apply H.symm.injective
    apply (oldPoint_isOpenEmbedding l.group).injective
    exact congrArg Subtype.val (D.injective he)
  have hNC (x : OrbitSurface Γ) : x ∈ downstairsCut Γ cut ↔ ‖coord x‖ = 1 :=
    singleton_cut_mem_iff_norm_eq_one Γ b coord hCoordInj hD x
  have hCoordOld (x : Old) : coord (H x) = D (oldInPlane P l x) := by
    change D (oldInPlane P l (H.symm (H x))) = _
    rw [H.symm_apply_apply]
  have hLabel (j : Fin k) : ‖D (labelInPlane P l j)‖ ≠ 1 := by
    intro he
    let u : sphere (0 : ℂ) 1 := ⟨D (labelInPlane P l j),by
      simpa only [mem_sphere,dist_zero_right] using he⟩
    obtain ⟨t,ht,hU⟩ := circleParam_surjOn (mem_univ u)
    let v : unitInterval := ⟨t,ht⟩
    have hEq : D (oldInPlane P l (H.symm (projection Γ (b.axis (v.val * b.period))))) =
        D (labelInPlane P l j) := (hD v).trans (congrArg Subtype.val hU)
    have hh : D (labelInPlane P l j) ∈ range (fun x : Old => D (oldInPlane P l x)) := ⟨_,hEq⟩
    rw [reference_old_plane_range P l D] at hh
    exact hh (mem_range_self j)
  have hV (j : Fin k) :
      ∃ x : CutPoint Γ cut, ConnectedComponents.mk x = cuspVertex Γ cut P₀ j ∧
        (‖coord (projection Γ x.val)‖ < 1 ↔ ‖D (labelInPlane P l j)‖ < 1) := by
    let inside := ‖D (labelInPlane P l j)‖ < 1
    let A : Set T := if inside then {p | ‖D p‖ < 1} else {p | 1 < ‖D p‖}
    have hOpen : IsOpen A := by
      by_cases hj : inside
      · simpa only [A,ite_eq_left hj] using isOpen_lt D.continuous.norm continuous_const
      · simpa only [A,ite_eq_right hj] using isOpen_lt continuous_const D.continuous.norm
    let V : Set Q := Subtype.val '' A
    have hPlaneOpen : IsOpen ({p : Q | p ≠ root}) := isOpen_compl_singleton
    have hVOpen := hPlaneOpen.isOpenEmbedding_subtypeVal.isOpenMap A hOpen
    have hCenter : newPoint l.group (peripheralCuspClass R.val l P j.castSucc) ∈ V := by
      refine ⟨labelInPlane P l j,?_,rfl⟩
      by_cases hj : inside
      · simpa only [A,ite_eq_left hj,mem_ofPred_eq] using hj
      · simpa only [A,ite_eq_right hj,mem_ofPred_eq] using
          lt_of_le_of_ne (not_lt.mp hj) (hLabel j).symm
    have hMembership (x : Old) (hx : oldPoint l.group x ∈ V) :
        (‖D (oldInPlane P l x)‖ < 1 ∧ inside) ∨ (1 < ‖D (oldInPlane P l x)‖ ∧ ¬ inside) := by
      obtain ⟨q,hq,he⟩ := hx
      have hA : oldInPlane P l x ∈ A := (Subtype.ext he : q = oldInPlane P l x) ▸ hq
      by_cases hj : inside
      · exact Or.inl ⟨by simpa only [A,ite_eq_left hj,mem_ofPred_eq] using hA,hj⟩
      · exact Or.inr ⟨by simpa only [A,ite_eq_right hj,mem_ofPred_eq] using hA,hj⟩
    have hAvoid (x : Old) (hx : oldPoint l.group x ∈ V) :
        H x ∉ downstairsCut Γ cut := by
      rw [hNC,hCoordOld]
      rcases hMembership x hx with h | h
      · exact h.1.ne
      · exact h.1.ne'
    obtain ⟨x,hx,hFix⟩ := marked_peripheral_fixes_cut_vertex_in_reference_neighborhood
      ρ l W hW cut j.castSucc V hVOpen hCenter hAvoid
    have he : P₀.generator j = e (P.generator j.castSucc) := by
      change e (P.generator (Fin.castAdd 1 j)) = _
      rfl
    have hActual := nonaxialVertex_eq_of_fixed Γ cut hCut (P₀.generator j) (P₀.primitive j)
      (parabolic_not_axial (P₀.parabolic j)) (ConnectedComponents.mk x) (he.symm ▸ hFix)
    refine ⟨x,hActual.symm,?_⟩
    change ‖D (oldInPlane P l (H.symm (projection Γ x.val)))‖ < 1 ↔ inside
    rcases hMembership _ hx with h | h
    · exact iff_of_true h.1 h.2
    · exact iff_of_false (not_lt_of_ge h.1.le) h.2
  let V₀ : Set Q := ((Subtype.val ∘ D.symm) '' closedBall (0:ℂ) 1)ᶜ
  have hCompact : IsCompact ((Subtype.val ∘ D.symm) '' closedBall (0:ℂ) 1) :=
    (isCompact_closedBall _ _).image (continuous_subtype_val.comp D.symm.continuous)
  have hRoot : root ∈ V₀ := by
    rintro ⟨x,_,he⟩
    exact (D.symm x).property he
  have hExt (x : Old) (hx : oldPoint l.group x ∈ V₀) : 1 < ‖coord (H x)‖ := by
    rw [hCoordOld]
    apply lt_of_not_ge
    intro h
    apply hx
    refine ⟨D (oldInPlane P l x),by simpa only [mem_closedBall,dist_zero_right] using h,?_⟩
    rw [Function.comp_apply,D.symm_apply_apply]
    rfl
  obtain ⟨xOut,hxOut,hFixOut⟩ := marked_peripheral_fixes_cut_vertex_in_reference_neighborhood ρ l W hW
    cut (Fin.last k) V₀ hCompact.isClosed.isOpen_compl hRoot
    (fun x hx he => (hExt x hx).ne' ((hNC _).mp he))
  have hxOutNorm : 1 < ‖coord (projection Γ xOut.val)‖ := by
    have h := hExt (H.symm (projection Γ xOut.val)) hxOut
    rwa [H.apply_symm_apply] at h
  obtain ⟨w,hw⟩ := exists_old_point_in_unit_disk P l D
  obtain ⟨z,hz⟩ := projection_surjective Γ (H w)
  have hzNorm : ‖coord (projection Γ z)‖ < 1 := by rwa [hz,hCoordOld]
  let xIn : CutPoint Γ cut := ⟨z,fun he => hzNorm.ne ((hNC _).mp he)⟩
  have hLen : 0 < carrierBoundaryLengths k L (Fin.last k) := by
    have he : (Fin.natAdd k (0 : Fin 1) : Fin (k+1)) = Fin.last k := by apply Fin.ext; simp
    rw [←he]
    simpa only [carrierBoundaryLengths,Fin.append_right] using hL 0
  have hpAx : IsAxial (p : PSL2) := ρ.property.boundary_axial _ hLen
  have hpPrim : IsPrimitiveDeck Γ p := by
    let q := P.generator (Fin.last k)
    have hq : IsPrimitiveDeck R.val q := P.primitive _
    refine ⟨fun h => hq.1 (e.injective (h.trans e.map_one.symm)),?_⟩
    intro d m hm he
    apply hq.2 (e.symm d) m hm
    change d^m = e q at he
    simpa only [map_pow,MulEquiv.symm_apply_apply] using congrArg e.symm he
  obtain ⟨r,hr⟩ : (axisSet (p : PSL2)).Nonempty := by
    obtain ⟨w',hw',t,ht,hMove⟩ := hpAx
    rw [axisSet_eq_range _ _ hw' t ht hMove]
    exact range_nonempty _
  have hCuff (s : ℍ) (hs' : s ∈ axisSet (p : PSL2)) :
      downstairsComponent Γ cut (ConnectedComponents.mk ⟨s,hAvoid hs'⟩) =
        downstairsComponent Γ cut (ConnectedComponents.mk xOut) :=
    (axial_shore_iff_conjugate_stabilizer Γ cut hCut p hpPrim hpAx hAvoid s hs' _).mpr
      ⟨1,by simpa only [one_mul,inv_one,mul_one] using hFixOut⟩
  have hShore := singleton_cut_shore_iff_norm_lt_one Γ b coord hCoord hSimple hNC xIn xOut hzNorm hxOutNorm
  have hDifferent : downstairsComponent Γ cut (ConnectedComponents.mk xOut) ≠
      downstairsComponent Γ cut (ConnectedComponents.mk xIn) :=
    fun he => hxOutNorm.not_gt ((hShore xOut).mp he)
  refine ⟨ConnectedComponents.mk xIn,⟨r,hAvoid hr⟩,hr,?_,?_,?_,?_⟩
  · intro x hx
    exact (hCuff x.val hx).trans (hCuff r hr).symm
  · exact (hCuff r hr).trans_ne hDifferent
  · intro v hv
    obtain ⟨q₁,q₂,hAll⟩ := singleton_waist_downstairs_cases Γ b hSimple
    have hUV : ∀ d : DownstairsVertex Γ cut,
        d = downstairsComponent Γ cut (ConnectedComponents.mk xIn) ∨
        d = downstairsComponent Γ cut (ConnectedComponents.mk xOut) := by
      rcases hAll (downstairsComponent Γ cut (ConnectedComponents.mk xIn)) with he | he
      · have he' := (hAll (downstairsComponent Γ cut (ConnectedComponents.mk xOut))).resolve_left
          (fun h => hDifferent (h.trans he.symm))
        intro d
        simpa only [←he,←he'] using hAll d
      · have he' := (hAll (downstairsComponent Γ cut (ConnectedComponents.mk xOut))).resolve_right
          (fun h => hDifferent (h.trans he.symm))
        intro d
        simpa only [←he,←he',or_comm] using hAll d
    exact (hUV _).resolve_right (fun he => hv (he.trans (hCuff r hr).symm))
  · intro j
    obtain ⟨x,hx,hl⟩ := hV j
    rw [←hx]
    exact hl.symm.trans (hShore x).symm

end WP.V5.Local.BorderedSource
