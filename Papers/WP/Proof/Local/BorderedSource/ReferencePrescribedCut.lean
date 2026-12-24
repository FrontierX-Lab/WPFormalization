import Papers.WP.Proof.Local.BorderedSource.ReferenceGeodesicShores
import Papers.WP.Proof.Local.BorderedSource.ReferenceCuspCutVertex
import Papers.WP.Proof.Local.BorderedSource.SingletonJordanSide

/-! A prescribed labelled split is realized in the literal singleton cut
of the original reference. The root label lies on its complementary shore. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.PlanarCutoffs WP.V5.Spectral.ActualCuspCountProof
open WP.Topology.PlanarJordanBridge

variable {R : CofiniteSurfaceGroup} {k : ℕ}
  (P : PeripheralSystem R.val (k+1)) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "Q" => FilledPoint l.group
local notation "e" => peripheralCuspClassEquiv R.val l P
local notation "root" => newPoint l.group (e (Fin.last k))
local notation "T" => {p : Q // p ≠ root}

/-- The exact original geodesic cut realizes each feasible labelled cusp
split. Its word is the actual deck endpoint of the chosen simple loop;
labels are the original cusp vertices of this very cut. -/
theorem actual_reference_cut_for_label_subset
    (hCap : ClosedPlanarBoundaryCapping)
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (hg : geometricGenus l.group hf = 0) (S : Finset (Fin k))
    (hCard : 2 ≤ S.card) (hProper : S.card < k) :
    ∃ (a : PSLAxis R.val) (f : ClosedLoop Old) (F : C(unitInterval,ℍ)),
      f.Simple ∧ WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘ F = f.map ∧
      F 1 = (a.deck : PSL2) • F 0 ∧
      let cut : Fin 1 → PSLAxis R.val := fun _ => a
      IsSimpleCut R.val cut ∧
      ∃ c : Vertex R.val cut,
        downstairsComponent R.val cut (cuspVertex R.val cut P (Fin.last k)) ≠ downstairsComponent R.val cut c ∧
        ∀ i : Fin k, i ∈ S ↔
          downstairsComponent R.val cut (cuspVertex R.val cut P i.castSucc) = downstairsComponent R.val cut c := by
  obtain ⟨i₁,h₁,i₂,h₂,hi⟩ := Finset.one_lt_card.mp (show 1 < S.card from hCard)
  obtain ⟨j,hj⟩ : ∃ j : Fin k, j ∉ S := by
    by_contra! hh
    have he : S = Finset.univ := Finset.eq_univ_of_forall hh
    simp [he] at hProper
  obtain ⟨D,f,a,hf',hs,hD,⟨F,hF,hEnd⟩,hInside,hOutside⟩ :=
    actual_reference_geodesic_shores_for_label_subset P l hCap hf hg S i₁ i₂ j hi h₁ h₂ hj
  let cut : Fin 1 → PSLAxis R.val := fun _ => a
  have hSimple : IsSimpleCut R.val cut := ⟨fun _ => hs,fun i j hij => False.elim (hij (Subsingleton.elim _ _))⟩
  let z (x : OrbitSurface R.val) := D (oldInPlane P l ((liftHomeomorph R.val l).symm x))
  have hz : Continuous z := D.continuous.comp
    ((continuous_oldInPlane P l).comp
      (liftHomeomorph R.val l).symm.continuous)
  have hZinj : Function.Injective z := by
    intro x y he
    apply (liftHomeomorph R.val l).symm.injective
    apply (oldPoint_isOpenEmbedding l.group).injective
    exact congrArg Subtype.val (D.injective he)
  have hNorm := singleton_cut_mem_iff_norm_eq_one R.val a z hZinj hD
  have hV : ∀ i : Fin k, ∃ x : CutPoint R.val cut,
      ConnectedComponents.mk x = cuspVertex R.val cut P i.castSucc ∧
      (‖z (projection R.val x.val)‖ < 1 ↔ i ∈ S) := by
    intro i
    let s : Set T := if i ∈ S then {p | ‖D p‖ < 1} else {p | 1 < ‖D p‖}
    have hsOpen : IsOpen s := by
      by_cases he : i ∈ S
      · simpa only [s,ite_eq_left he] using isOpen_lt D.continuous.norm continuous_const
      · simpa only [s,ite_eq_right he] using isOpen_lt continuous_const D.continuous.norm
    have hTp : IsOpen ({p : Q | p ≠ root}) := isOpen_compl_singleton
    let U : Set Q := Subtype.val '' s
    have hu : IsOpen U := hTp.isOpenEmbedding_subtypeVal.isOpenMap _ hsOpen
    have hCenter : newPoint l.group (peripheralCuspClass R.val l P i.castSucc) ∈ U := by
      refine ⟨labelInPlane P l i,?_,rfl⟩
      by_cases he : i ∈ S
      · simpa only [s,ite_eq_left he,mem_ofPred_eq] using hInside i he
      · simpa only [s,ite_eq_right he,mem_ofPred_eq] using hOutside i he
    have hMem (x : Old) (hx : oldPoint l.group x ∈ U) : oldInPlane P l x ∈ s := by
      obtain ⟨q,hq,he⟩ := hx
      exact (show q = oldInPlane P l x from Subtype.ext he) ▸ hq
    have hAvoid (x : Old) (hx : oldPoint l.group x ∈ U) :
        liftHomeomorph R.val l x ∉ downstairsCut R.val cut := by
      have hm := hMem x hx
      have hxy : z (liftHomeomorph R.val l x) = D (oldInPlane P l x) := by
        change D (oldInPlane P l ((liftHomeomorph R.val l).symm (liftHomeomorph R.val l x))) = _
        rw [Homeomorph.symm_apply_apply]
      rw [hNorm,hxy]
      by_cases he : i ∈ S
      · exact (show ‖D (oldInPlane P l x)‖ < 1 from by simpa only [s,ite_eq_left he,mem_ofPred_eq] using hm).ne
      · exact (show 1 < ‖D (oldInPlane P l x)‖ from by simpa only [s,ite_eq_right he,mem_ofPred_eq] using hm).ne'
    obtain ⟨x,hx,hX⟩ := actual_cusp_vertex_hits_filled_neighborhood P l cut hSimple i.castSucc U hu hCenter hAvoid
    have hm := hMem _ hx
    refine ⟨x,hX,?_⟩
    change ‖D (oldInPlane P l ((liftHomeomorph R.val l).symm (projection R.val x.val)))‖ < 1 ↔ i ∈ S
    by_cases he : i ∈ S
    · simp only [he,iff_true]
      simpa only [s,ite_eq_left he,mem_ofPred_eq] using hm
    · simp only [he,iff_false]
      exact not_lt_of_ge (show 1 < ‖D (oldInPlane P l ((liftHomeomorph R.val l).symm (projection R.val x.val)))‖
        from by simpa only [s,ite_eq_right he,mem_ofPred_eq] using hm).le
  let K : Set Q := (Subtype.val ∘ D.symm) '' closedBall (0:ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image
    (continuous_subtype_val.comp D.symm.continuous)
  have hRoot : root ∈ Kᶜ := by
    rintro ⟨x,_,he⟩
    exact (D.symm x).property he
  have hRootOut (x : Old) (hx : oldPoint l.group x ∈ Kᶜ) : 1 < ‖D (oldInPlane P l x)‖ := by
    apply lt_of_not_ge
    intro h
    apply hx
    refine ⟨D (oldInPlane P l x),by simpa only [mem_closedBall,dist_zero_right] using h,?_⟩
    rw [Function.comp_apply,D.symm_apply_apply]
    rfl
  have hRootAvoid (x : Old) (hx : oldPoint l.group x ∈ Kᶜ) :
      liftHomeomorph R.val l x ∉ downstairsCut R.val cut := by
    rw [hNorm,show z (liftHomeomorph R.val l x) = D (oldInPlane P l x) by
      change D (oldInPlane P l ((liftHomeomorph R.val l).symm (liftHomeomorph R.val l x))) = _
      rw [Homeomorph.symm_apply_apply]]
    exact (hRootOut x hx).ne'
  obtain ⟨xr,hxr,hVr⟩ := actual_cusp_vertex_hits_filled_neighborhood P l cut hSimple (Fin.last k)
    Kᶜ hK.isClosed.isOpen_compl hRoot hRootAvoid
  have hXR : 1 < ‖z (projection R.val xr.val)‖ := hRootOut _ hxr
  obtain ⟨xs,_,hXs⟩ := hV i₁
  have hShore := singleton_cut_shore_iff_norm_lt_one R.val a z hz hs hNorm xs xr
    (hXs.mpr h₁) hXR
  refine ⟨a,f,F,hf',hF,hEnd,hSimple,ConnectedComponents.mk xs,?_,?_⟩
  · rw [←hVr]
    exact fun h => (not_lt_of_ge hXR.le) ((hShore xr).mp h)
  · intro i
    obtain ⟨x,hX,hx⟩ := hV i
    rw [←hX]
    exact hx.symm.trans (hShore x).symm

end WP.V5.Local.BorderedSource
