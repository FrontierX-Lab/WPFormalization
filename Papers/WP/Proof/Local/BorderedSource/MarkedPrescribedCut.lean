import Papers.WP.Proof.Local.BorderedSource.MarkedReferenceStraightening
import Papers.WP.Proof.Local.BorderedSource.ReferenceGeodesicShores
import Papers.WP.Proof.Local.BorderedSource.MarkedPeripheralCutVertex
import Papers.WP.Proof.Local.BorderedSource.MarkedCuffAvoidance
import Papers.WP.Proof.Local.BorderedSource.ReferenceRootCuff
import Papers.WP.Proof.Local.BorderedSource.SingletonJordanSide

/-! The prescribed cusp partition is carried through the same positive
boundary marking and read on the actual two shores of its geodesic cut. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Spectral.PlanarCutoffs WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Spectral (carrierBoundaryLengths)
open WP.Topology.PlanarJordanBridge WP.Topology.FreePuncturedWinding
open WP.Topology.SimpleLoopPrimitive (mapLoop mapLoop_eq_of_pointwise)

variable {R : CofiniteSurfaceGroup} {k : ℕ} (P : PeripheralSystem R.val (k+1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "Q" => FilledPoint l.group
local notation "e₀" => peripheralCuspClassEquiv R.val l P
local notation "root" => newPoint l.group (e₀ (Fin.last k))
local notation "T" => {p : Q // p ≠ root}

/-- The reference word for a prescribed cusp set is chosen before the
positive cuff length and the actual marked representation. Every member
of every fixed positive length fibre has the true cut of that same word. -/
theorem actual_fixed_reference_word_for_marked_label_subset
    (hCap : ClosedPlanarBoundaryCapping)
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (hg : geometricGenus l.group hf = 0)
    (S : Finset (Fin k)) (hCard : 2 ≤ S.card) (hProper : S.card < k) :
    ∃ a : PSLAxis R.val,
      ∀ (L : Fin 1 → ℝ) (hL : ∀ i, 0 < L i)
        (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L))
        (l' : SL2Lift (Deck (BorderedWP.markedImage ρ)))
        [DiscreteTopology l'.group] [IsCancelSMul l'.group ℍ],
      let Γ := BorderedWP.markedImage ρ
      let e := markedReferenceDeckEquiv ρ
      let p := e (P.generator (Fin.natAdd k (0 : Fin 1)))
      ∃ b : PSLAxis Γ,
        b.deck = e a.deck ∧
        let cut : Fin 1 → PSLAxis Γ := fun _ => b
        IsSimpleCut Γ cut ∧
        ∃ (c : Vertex Γ cut) (r : CutPoint Γ cut),
          r.val ∈ axisSet (p : PSL2) ∧
          downstairsComponent Γ cut (ConnectedComponents.mk r) ≠ downstairsComponent Γ cut c ∧
          ∀ j : Fin k, j ∈ S ↔
            downstairsComponent Γ cut (cuspVertex Γ cut (markedCuspPeripherals hL ρ) j) =
              downstairsComponent Γ cut c := by
  classical
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1 < S.card from hCard)
  obtain ⟨u,hu⟩ : ∃ u : Fin k, u ∉ S := by
    by_contra! h
    simp [Finset.eq_univ_of_forall h] at hProper
  obtain ⟨E,f,g,a,hs,_,hfg,_,_,⟨F,hF,hEnd⟩,hInside,hOutside⟩ :=
    actual_reference_geodesic_for_label_subset P l hCap hf hg S i j u hij hi hj hu
  refine ⟨a,?_⟩
  intro L hL ρ l' hDiscrete hFree
  dsimp only
  let Γ := BorderedWP.markedImage ρ
  let e := markedReferenceDeckEquiv ρ
  let P₀ := markedCuspPeripherals hL ρ
  let p := e (P.generator (Fin.natAdd k (0 : Fin 1)))
  let E₀ := liftHomeomorph R.val l
  let f₀ := mapLoop (⟨E₀,E₀.continuous⟩ : C(Old,OrbitSurface R.val)) f
  have hs₀ : f₀.Simple := fun s hs' t ht' he => hs hs' ht' (E₀.injective he)
  have hF₀ : projection R.val ∘ F = f₀.map := by
    funext t
    exact congrArg E₀ (congrFun hF t)
  obtain ⟨W,hW,b,g',hWord,hSimple,hsB,hAxis,hGeod⟩ :=
    actual_marked_axis_of_original_reference_loop ρ l l' a f₀ hs₀ F hF₀ hEnd
  let H := E₀.trans (markedOrbitHomeomorph e W hW)
  let pull : C(WP.Geometry.HyperbolicModel.OrbitSurface l'.group,Old) :=
    ⟨(liftHomeomorph Γ l').trans H.symm, ((liftHomeomorph Γ l').trans H.symm).continuous⟩
  let w := mapLoop pull g'
  have hw : w.Simple := fun s hs' t ht' he =>
    hSimple hs' ht' (((liftHomeomorph Γ l').trans H.symm).injective he)
  have hfw : f.FreelyHomotopic w := by
    have hv := mapLoop_freelyHomotopic pull hGeod
    have he :
        mapLoop pull (mapLoop ⟨(markedOrbitHomeomorph e W hW).trans (liftHomeomorph Γ l').symm,
          ((markedOrbitHomeomorph e W hW).trans (liftHomeomorph Γ l').symm).continuous⟩ f₀) = f := by
      apply mapLoop_eq_of_pointwise
      intro t
      change H.symm (liftHomeomorph Γ l' ((liftHomeomorph Γ l').symm (H (f.map t)))) = f.map t
      rw [Homeomorph.apply_symm_apply,Homeomorph.symm_apply_apply]
    rw [he] at hv
    exact hv
  have hWinding (x : Fin k) :
      closedWinding (mapLoop (shiftMap P l E x) w) = closedWinding (mapLoop (shiftMap P l E x) g) :=
    (closedWinding_eq_of_freelyHomotopic (mapLoop_freelyHomotopic (shiftMap P l E x) hfw)).symm.trans
      (closedWinding_eq_of_freelyHomotopic (mapLoop_freelyHomotopic (shiftMap P l E x) hfg))
  obtain ⟨D,hTrace,hIn,hOut⟩ := reference_Jordan_shores_of_label_winding P l E w hw i S
    (fun x hx => (hWinding x).trans (hInside x hx)) (fun x hx => (hWinding x).trans (hOutside x hx))
  let coord (x : OrbitSurface Γ) : ℂ := D (oldInPlane P l (H.symm x))
  have hCoord : Continuous coord := D.continuous.comp ((continuous_oldInPlane P l).comp H.symm.continuous)
  have hCoordInj : Function.Injective coord := by
    intro s t he
    apply H.symm.injective
    apply (oldPoint_isOpenEmbedding l.group).injective
    exact congrArg Subtype.val (D.injective he)
  let cut : Fin 1 → PSLAxis Γ := fun _ => b
  have hCut : IsSimpleCut Γ cut := ⟨fun _ => hsB,fun x y h => (h (Subsingleton.elim _ _)).elim⟩
  have hNC (x : OrbitSurface Γ) : x ∈ downstairsCut Γ cut ↔ ‖coord x‖ = 1 :=
    singleton_cut_mem_iff_norm_eq_one Γ b coord hCoordInj (fun t => by
      rw [←hAxis t]
      exact hTrace t) x
  have hCoordOld (x : Old) : coord (H x) = D (oldInPlane P l x) := by
    change D (oldInPlane P l (H.symm (H x))) = _
    rw [H.symm_apply_apply]
  have hV (j : Fin k) :
      ∃ x : CutPoint Γ cut, ConnectedComponents.mk x = cuspVertex Γ cut P₀ j ∧
        (‖coord (projection Γ x.val)‖ < 1 ↔ j ∈ S) := by
    let A : Set T := if j ∈ S then {p | ‖D p‖ < 1} else {p | 1 < ‖D p‖}
    have hOpen : IsOpen A := by
      by_cases hj : j ∈ S
      · simpa only [A,ite_eq_left hj] using isOpen_lt D.continuous.norm continuous_const
      · simpa only [A,ite_eq_right hj] using isOpen_lt continuous_const D.continuous.norm
    let V : Set Q := Subtype.val '' A
    have hPlaneOpen : IsOpen ({p : Q | p ≠ root}) := isOpen_compl_singleton
    have hVOpen : IsOpen V := hPlaneOpen.isOpenEmbedding_subtypeVal.isOpenMap A hOpen
    have hCenter : newPoint l.group (peripheralCuspClass R.val l P j.castSucc) ∈ V := by
      refine ⟨labelInPlane P l j,?_,rfl⟩
      by_cases hj : j ∈ S
      · simpa only [A,ite_eq_left hj,mem_ofPred_eq] using hIn j hj
      · simpa only [A,ite_eq_right hj,mem_ofPred_eq] using hOut j hj
    have hMembership (x : Old) (hx : oldPoint l.group x ∈ V) :
        (‖D (oldInPlane P l x)‖ < 1 ∧ j ∈ S) ∨ (1 < ‖D (oldInPlane P l x)‖ ∧ j ∉ S) := by
      obtain ⟨q,hq,he⟩ := hx
      have hA : oldInPlane P l x ∈ A := (Subtype.ext he : q = oldInPlane P l x) ▸ hq
      by_cases hj : j ∈ S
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
    (fun x hx => fun he => (hExt x hx).ne' ((hNC _).mp he))
  have hxOutNorm : 1 < ‖coord (projection Γ xOut.val)‖ := by
    have h := hExt (H.symm (projection Γ xOut.val)) hxOut
    rwa [H.apply_symm_apply] at h
  obtain ⟨xIn,hxIn,hxInNorm⟩ := hV i
  have hInNorm := hxInNorm.mpr hi
  have hLen : 0 < carrierBoundaryLengths k L (Fin.natAdd k (0 : Fin 1)) := by
    simpa only [carrierBoundaryLengths,Fin.append_right] using hL 0
  have hAvoid := marked_reference_cut_avoids_positive_cuff ρ a b hWord _ hLen
  have hpAx : IsAxial (p : PSL2) := ρ.property.boundary_axial _ hLen
  have hpPrim : IsPrimitiveDeck Γ p := by
    let q := P.generator (Fin.natAdd k (0 : Fin 1))
    have hq : IsPrimitiveDeck R.val q := P.primitive _
    refine ⟨fun h => hq.1 (e.injective (h.trans e.map_one.symm)),?_⟩
    intro c m hm he
    apply hq.2 (e.symm c) m hm
    change c^m = e q at he
    simpa only [map_pow,MulEquiv.symm_apply_apply] using congrArg e.symm he
  obtain ⟨r,hr⟩ : (axisSet (p : PSL2)).Nonempty := by
    obtain ⟨v,hv,t,ht,hvMove⟩ := hpAx
    rw [axisSet_eq_range _ _ hv t ht hvMove]
    exact range_nonempty _
  have hRootFix : p ∈ componentStabilizer Γ cut (ConnectedComponents.mk xOut) := by
    change e (P.generator (Fin.natAdd k (0 : Fin 1))) ∈ _
    have he : (Fin.natAdd k (0 : Fin 1) : Fin (k+1)) = Fin.last k := by apply Fin.ext; simp
    rw [he]
    exact hFixOut
  have hCuff : downstairsComponent Γ cut (ConnectedComponents.mk ⟨r,hAvoid hr⟩) =
      downstairsComponent Γ cut (ConnectedComponents.mk xOut) :=
    (axial_shore_iff_conjugate_stabilizer Γ cut hCut p hpPrim hpAx hAvoid r hr (ConnectedComponents.mk xOut)).mpr
      ⟨1,by simpa only [one_mul,inv_one,mul_one] using hRootFix⟩
  have hShore := singleton_cut_shore_iff_norm_lt_one Γ b coord hCoord hsB hNC xIn xOut hInNorm hxOutNorm
  refine ⟨b,hWord,hCut,ConnectedComponents.mk xIn,⟨r,hAvoid hr⟩,hr,?_,?_⟩
  · rw [hCuff]
    exact fun h => (not_lt_of_ge hxOutNorm.le) ((hShore xOut).mp h)
  · intro j
    obtain ⟨x,hx,hLaw⟩ := hV j
    rw [←hx]
    exact hLaw.symm.trans (hShore x).symm

/-- For the same actual positive cuff and the same chosen reference word,
every feasible subset is realized as exactly the original cusp labels
of a true cut shore, with the inherited cuff in its other component. -/
theorem actual_marked_cut_for_reference_label_subset
    (hCap : ClosedPlanarBoundaryCapping)
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (hg : geometricGenus l.group hf = 0)
    (L : Fin 1 → ℝ) (hL : ∀ i, 0 < L i)
    (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L))
    (l' : SL2Lift (Deck (BorderedWP.markedImage ρ))) [DiscreteTopology l'.group] [IsCancelSMul l'.group ℍ]
    (S : Finset (Fin k)) (hCard : 2 ≤ S.card) (hProper : S.card < k) :
    let Γ := BorderedWP.markedImage ρ
    let e := markedReferenceDeckEquiv ρ
    let p := e (P.generator (Fin.natAdd k (0 : Fin 1)))
    ∃ (a : PSLAxis R.val) (b : PSLAxis Γ),
      b.deck = e a.deck ∧
      let cut : Fin 1 → PSLAxis Γ := fun _ => b
      IsSimpleCut Γ cut ∧
      ∃ (c : Vertex Γ cut) (r : CutPoint Γ cut),
        r.val ∈ axisSet (p : PSL2) ∧
        downstairsComponent Γ cut (ConnectedComponents.mk r) ≠ downstairsComponent Γ cut c ∧
        ∀ j : Fin k, j ∈ S ↔
          downstairsComponent Γ cut (cuspVertex Γ cut (markedCuspPeripherals hL ρ) j) =
            downstairsComponent Γ cut c := by
  obtain ⟨a,ha⟩ := actual_fixed_reference_word_for_marked_label_subset P l hCap hf hg S hCard hProper
  obtain ⟨b,hb⟩ := ha L hL ρ l'
  exact ⟨a,b,hb⟩

end WP.V5.Local.BorderedSource
