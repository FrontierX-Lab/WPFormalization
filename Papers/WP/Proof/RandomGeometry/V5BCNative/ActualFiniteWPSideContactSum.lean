import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPAxialContactFrames
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNPhysicalContactDerivative
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginDecorationWitness

/-! The true separating twist derivative of an original quotient side is
exactly the period crossing rate, summed over its original cuff contacts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups BigOperators
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.Stage1.CuspFourier
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry R.val n) (o : Fin n)
  (a : PSLAxis R.val) (D : CutSides a)

local notation "Γ" => R.val
local notation "Cut" => (fun _ : Fin 1 => a)
local notation "V" => CutTree.Vertex Γ Cut
local notation "Tree" => dualGraph Γ Cut
local notation "Cell" => ActualOriginQuotientFanCell S o
local notation "Contact" => ActualOriginAxialBaseWallContacts S o a
local notation "L0" => orderedLiftedWall Γ Cut 0 1
local notation "dL" => actualSingleCutComponentEquiv Γ a D.left
local notation "dR" => actualSingleCutComponentEquiv Γ a D.right

set_option maxHeartbeats 1500000 in
-- The contact enumeration, distinct dart list and two normalized endpoints have the same native cut.
/-- One physical coorientation serves every side of every original quotient
triangle. At each side, precisely its original chamber-path contacts contribute. -/
theorem exists_actual_origin_wp_side_contact_sum
    [Fintype Contact] [DecidableEq Cell]
    (hSimple : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (rho : Representation R) (hIdentity : ∀ d : Deck Γ, rho.hom d = (d : PSL2))
    (σ : ℝ → Representation R) (Q : SL(2, ℝ)) (hSep : SeparatingPresentation.{0} D)
    (hTw : ∀ t, SeparatingTwistRelation D rho (σ t) Q t)
    (γ : S.lift.group) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hWord : S.lift.equivalence γ = a.deck) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (T : Contact → ActualOriginLiftedFanCell S o) (P : Contact → Fin 3 → ℝ)
        (_hT : ∀ c, c.val = ((T c).1, orderedLiftedWall Γ Cut 0
          (S.lift.equivalence (T c).2⁻¹)))
        (_hP : ∀ c k, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (conjugator (γ : SL(2, ℝ)) hγ))
          (finiteKleinIdeal (P c k)) = actualOriginLiftedFanVertex S o (T c) k)
        (t : Cell) (k : Fin 3) (d e : Deck Γ) (_hd : IsParabolicPSL (d : PSL2))
        (_he : IsParabolicPSL (e : PSL2)) (M N : SL(2, ℝ))
        (_hM : project M * (d : PSL2) * (project M)⁻¹ = project (unipotent 1))
        (_hN : project N * (e : PSL2) * (project N)⁻¹ = project (unipotent 1))
        (_hPM : originKleinPole M = actualOriginQuotientFanVertex S o t k)
        (_hPN : originKleinPole N = actualOriginQuotientFanVertex S o t (k + 1))
        (_hMN : originKleinPole M ≠ originKleinPole N)
        (M' N' : ℝ → SL(2, ℝ))
        (_hM' : ∀ r, project (M' r) * (σ r).hom d * (project (M' r))⁻¹ = project (unipotent 1))
        (_hN' : ∀ r, project (N' r) * (σ r).hom e * (project (N' r))⁻¹ = project (unipotent 1)),
        HasDerivAt (fun r => Real.log (actualOriginPhysicalLambda (M' r) (N' r)))
          (∑ c ∈ Finset.univ.filter (fun c : Contact => c.val.1 = t),
            actualOriginCoorientedCrossingRate ε (P c k) (P c (k + 1))) 0 := by
  classical
  let ℓ := physicalLength ((a.deck : Deck Γ) : PSL2)
  have hNorm := (hTw 0).1
  change 0 < physicalLength (rho.hom a.deck) ∧ rho.hom a.deck =
    physicalAxisTranslation Q (physicalLength (rho.hom a.deck)) at hNorm
  rw [hIdentity] at hNorm
  have hQ : project (Q * diagonal ℓ * Q⁻¹) = (a.deck : PSL2) := hNorm.2.symm
  have hG (g : S.lift.group) : project (g : SL(2, ℝ)) = (S.lift.equivalence g : PSL2) :=
    S.lift.projects g
  obtain ⟨_,hQA,hV⟩ := actual_origin_wp_primitive_frame Γ a γ hγ ((hG γ).trans (by rw [hWord]))
    Q ℓ hNorm.1 hQ
  let V₀ := conjugator (γ : SL(2, ℝ)) hγ
  have hL : (L0).val = range (conjugateAxis Q) := by
    simpa only [one_mul] using actual_origin_wp_translated_wall_frame Γ a 1 1 Q (by simp) hQA
  have hLeft : (L0).val ⊆ frontier (CutTree.componentRegion Γ Cut dL) := by
    rw [actualSingleCutComponentEquiv_region]
    change (fun z : ℍ => (((1 : Deck Γ) : PSL2)) • z) '' range a.axis ⊆ _
    simpa [axisWall] using D.leftFrontier
  have hRight : (L0).val ⊆ frontier (CutTree.componentRegion Γ Cut dR) := by
    rw [actualSingleCutComponentEquiv_region]
    change (fun z : ℍ => (((1 : Deck Γ) : PSL2)) • z) '' range a.axis ⊆ _
    simpa [axisWall] using D.rightFrontier
  have hCut : IsSimpleCut Γ Cut :=
    ⟨fun _ => hSimple,fun j l h => (h (Subsingleton.elim j l)).elim⟩
  obtain ⟨hTree,hAdj,_,_,_,_,_⟩ := actual_single_cuff_tree_readout Γ a D hSimple
  obtain ⟨ε,hε,hCoeff⟩ := actual_origin_fn_periodic_cut_contact_coefficients Γ Cut hCut
    L0 Q hL hAdj.ne hLeft hRight
  refine ⟨ε,hε,?_⟩
  intro T P hT hP t k d e hd he M N hM hN hPM hPN hMN M' N' hM' hN'
  obtain ⟨x,hx,hX,hxOff⟩ := actual_origin_wp_cusp_row_cut_chamber S a d hd M hM
  obtain ⟨y,hy,hY,hyOff⟩ := actual_origin_wp_cusp_row_cut_chamber S a e he N hN
  obtain ⟨p,hp⟩ := hTree.1.exists_isPath x y
  have hMinor := actual_origin_nonzero_lower_row_minor_of_distinct_poles M N hMN
  have hContact := actual_origin_wp_cut_path_dart_contact S o a hCut γ hγ hWord t k M N hPM hPN
    hMN p hp hX hY hxOff hyOff
  obtain ⟨L,hLen,contact,weight,hDart,hWall,hWeight,hOff,hDeriv⟩ :=
    actual_origin_fn_side_derivative_on_distinct_physical_contacts S o a D a hSimple rho σ Q
      hSep hTw p hp d e hx hy M N M' N' 1 1 one_ne_zero one_ne_zero hMinor
      (by rwa [hIdentity]) (by rwa [hIdentity]) hM' hN' t (Equiv.refl _) hContact
  let g (c : Contact) := S.lift.equivalence (T c).2⁻¹
  let B (c : Contact) := ((T c).2 : SL(2, ℝ))⁻¹ * V₀
  have hWallT (c : Contact) : c.val.2 = orderedLiftedWall Γ Cut 0 (g c) := congrArg Prod.snd (hT c)
  have hBWord (c : Contact) : project (B c * diagonal ℓ * (B c)⁻¹) =
      ((g c * a.deck * (g c)⁻¹ : Deck Γ) : PSL2) := by
    simpa only [g,B,map_inv,inv_inv] using
      actual_origin_contact_frame_marked_word S o (T c) V₀ ℓ a.deck hV
  have hVRange : range a.axis = range (conjugateAxis V₀) :=
    (actual_origin_wp_primitive_frame Γ a γ hγ ((hG γ).trans (by rw [hWord])) V₀ ℓ hNorm.1 hV).2.1
  have hBRange (c : Contact) : c.val.2.val = range (conjugateAxis (B c)) := by
    rw [hWallT c]
    exact actual_origin_wp_translated_wall_frame Γ a (g c) ((T c).2 : SL(2, ℝ))⁻¹ V₀
      (by simpa only [g,Subgroup.coe_inv] using hG (T c).2⁻¹) hVRange
  have hRates : ∀ c ∈ Finset.univ.filter (fun c : Contact => c.val.1 = t),
      weight c = actualOriginCoorientedCrossingRate ε (P c k) (P c (k + 1)) := by
    intro c hc
    have hct : (T c).1 = t := (congrArg Prod.fst (hT c)).symm.trans (Finset.mem_filter.mp hc).2
    have hMrow := actual_origin_contact_frame_finite_row S o (T c) k V₀ M (P c k) (hP c k)
      (by rwa [hct])
    have hNrow := actual_origin_contact_frame_finite_row S o (T c) (k + 1) V₀ N (P c (k + 1))
      (hP c (k + 1)) (by rwa [hct])
    change (M * B c) 1 0 ≠ 0 ∧ actualOriginCuspRowPosition (M * B c) = P c k at hMrow
    change (N * B c) 1 0 ≠ 0 ∧ actualOriginCuspRowPosition (N * B c) = P c (k + 1) at hNrow
    have hP0 (j : Fin 3) :=
      actual_origin_contact_frame_pole_ne_zero S o γ hγ (T c) j (P c j) (hP c j)
    have hXM : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (B c)) (finiteKleinIdeal (P c k)) ∈
        closure (klein '' CutTree.componentRegion Γ Cut x) := by
      rwa [←hMrow.2,actual_origin_wp_axial_pole_readout M (B c) hMrow.1]
    have hYN : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (B c))
        (finiteKleinIdeal (P c (k + 1))) ∈ closure (klein '' CutTree.componentRegion Γ Cut y) := by
      rwa [←hNrow.2,actual_origin_wp_axial_pole_readout N (B c) hNrow.1]
    by_cases hIn : c ∈ range contact
    · obtain ⟨j,rfl⟩ := hIn
      let b := p.darts.get (Fin.cast hLen j)
      have hb : b ∈ p.darts := List.get_mem _ _
      have hDb := hDart.get (i := j.val) (Fin.cast hLen j).isLt j.isLt
      obtain ⟨g₀,G,hWall₀,hG₀,hA,hSign⟩ := actual_origin_signed_insertion_reads_its_cut_dart_wall
        a D hCut rho Q b (L.get j) hDb
      rw [hIdentity] at hG₀
      have hMove : actualOriginCutDartWall Cut b = moveWall Γ Cut g₀ L0 := by
        rwa [moveWall_orderedLiftedWall,mul_one]
      have hWallEq : orderedLiftedWall Γ Cut 0 g₀ = orderedLiftedWall Γ Cut 0 (g (contact j)) := by
        rw [←hWall₀,←hWallT]
        exact (congrArg Prod.snd (hWall j)).symm
      have hAWord : project ((G * Q) * diagonal ℓ * (G * Q)⁻¹) =
          ((g₀ * a.deck * g₀⁻¹ : Deck Γ) : PSL2) := by
        rw [show G * Q * diagonal ℓ * (G * Q)⁻¹ = G * (Q * diagonal ℓ * Q⁻¹) * G⁻¹ by group,
          project.map_mul,project.map_mul,project.map_inv,hG₀,hQ,Subgroup.coe_mul,
          Subgroup.coe_mul,Subgroup.coe_inv]
      have hAB : project ((G * Q) * diagonal ℓ * (G * Q)⁻¹) =
          project (B (contact j) * diagonal ℓ * (B (contact j))⁻¹) := by
        rw [hAWord,hBWord,actual_origin_same_lifted_wall_marked_word a g₀ _ hWallEq]
      obtain ⟨r,hr,hDilate⟩ := actual_origin_fn_positive_axial_frames_pole_dilation
        (G * Q) (B (contact j)) ℓ hNorm.1 hAB
      have hMA := (hDilate M).1.mpr hMrow.1
      have hNA := (hDilate N).1.mpr hNrow.1
      have hM0 : actualOriginCuspRowPosition (M * (G * Q)) ≠ 0 := by
        intro h
        exact hP0 k (by rw [←hMrow.2,(hDilate M).2,h,mul_zero])
      have hN0 : actualOriginCuspRowPosition (N * (G * Q)) ≠ 0 := by
        intro h
        exact hP0 (k + 1) (by rw [←hNrow.2,(hDilate N).2,h,mul_zero])
      rw [hWeight j,show L.get j = (G*Q,(L.get j).2) from Prod.ext hA rfl,←hMrow.2,←hNrow.2]
      apply hCoeff g₀ G hG₀ p hp b hb hMove _
        (hSign.imp id (fun h => ⟨h.1,h.2.2,h.2.1⟩)) M N (B (contact j)) ℓ hNorm.1 hAB
        hMA hNA hM0 hN0
      · rwa [actual_origin_wp_axial_pole_readout M (G * Q) hMA]
      · rwa [actual_origin_wp_axial_pole_readout N (G * Q) hNA]
    · rw [hOff c hIn]
      symm
      apply actual_origin_fn_contact_rate_zero_off_side_path Γ Cut hCut c.val.2 (B c)
        (hBRange c) p hp _ ε (hP0 k) (hP0 (k + 1)) hXM hYN
      intro hmem
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hmem
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hb
      let j₀ := Fin.cast hLen.symm j
      have hj₀ : Fin.cast hLen j₀ = j := by simp [j₀]
      apply hIn
      refine ⟨j₀,Subtype.ext ?_⟩
      rw [hWall j₀,hj₀,hj,he]
      exact Prod.ext (Finset.mem_filter.mp hc).2.symm rfl
  have hSum := Finset.sum_congr rfl hRates
  rwa [hSum] at hDeriv

end WP.V5.Brownian.BC
