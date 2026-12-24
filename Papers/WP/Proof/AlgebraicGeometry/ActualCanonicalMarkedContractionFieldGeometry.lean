import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalExceptionalLine
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionUnchangedFieldPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleAlgebraicallyClosedPointLift
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedContractionChartCover

/-! The original geometric contraction is unchanged, or has exactly its actual attached exceptional line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

local instance actualGeometricClassificationNodeRing {B : Type} [CommRing B] (u w : B) :
    CommRing (OriginalRing u w) := inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

private theorem exceptionalLine_of_specialized_comparison {K : Type} [Field K]
    {E X A Q : Scheme.{0}} (c : E ⟶ X) (u w : K) (hu : u = 0) (hw : w = 0)
    (a : A ⟶ X) (b : A ⟶ Spec (CommRingCat.of (OriginalRing u w)))
    (j : Q ⟶ E) (d : Q ⟶ expandedCurve u w) (k : Q ⟶ A)
    [Etale a] [Etale b] [Etale j] [Etale d]
    (hLeft : IsPullback j k c a) (hRight : IsPullback d k (contraction u w) b)
    (v : Spec (CommRingCat.of K) ⟶ Q) (t : Spec (CommRingCat.of K) ⟶ X)
    (hOld : (v ≫ k) ≫ a = t)
    (hNode : (v ≫ k) ≫ b = Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom))
    (hStd : (v ≫ d) ≫ expandedProjection u w = 𝟙 _)
    (hLaurent : (v ≫ d) (IsLocalRing.closedPoint K) ∈ Set.range (expandedMarkChart u w)) :
    Nonempty (ActualCanonicalExceptionalLine c t (v ≫ j)) := by
  subst u w
  exact actualCanonicalExceptionalLine_of_nodalComparison c a b j d k hLeft hRight v t hOld hNode hStd hLaurent

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [X.IsSeparated]
    (f : X ⟶ Y) (σ : Y ⟶ X) [IsClosedImmersion σ] (hσ : σ ≫ f = 𝟙 Y)

private abbrev c := actualIdealDualRelativeProj_toBase σ.ker
private abbrev q := c σ ≫ f
variable (s : Y ⟶ actualIdealDualRelativeProj σ.ker) (hs : s ≫ c σ = σ)

include hσ hs in
omit [IsClosedImmersion σ] in
private theorem hSection : s ≫ q f σ = 𝟙 Y := by
  rw [← Category.assoc, hs, hσ]

variable {K : Type} [Field K] [IsAlgClosed K]
    (t : Spec (CommRingCat.of K) ⟶ Y)

private abbrev oldMark := actualContractionOriginalFieldMark f σ hσ t
private abbrev newMark := actualContractionOriginalFieldMark (q f σ) s (hSection f σ hσ s hs) t
private abbrev Q := actualContractionBaseChange (c σ) f t

/-- Over an algebraically closed field every original marked contraction
either has singleton fibres, or has its genuine exceptional line with both attachments. -/
theorem actualCanonicalMarkedContraction_fieldGeometry
    (h : ActualMarkedContractionChartAt f σ s (t (IsLocalRing.closedPoint K))) :
    Function.Injective (Q f σ t) ∨
      Nonempty (ActualCanonicalExceptionalLine (Q f σ t) (oldMark f σ hσ t) (newMark f σ hσ s hs t)) := by
  let k₀ : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  let s₀ := oldMark f σ hσ t
  let s₁ := newMark f σ hσ s hs t
  let φ := Q f σ t
  have hInject
      (hSingle : ∀ x y : ↥(pullback (q f σ) t), φ x = s₀ k₀ → φ y = s₀ k₀ → x = y) :
      Function.Injective φ := by
    intro x y hEq
    by_cases hx : φ x = s₀ k₀
    · exact hSingle x y hx (hEq.symm.trans hx)
    · have hSupp : pullback.fst f t (φ x) ∉ (σ.ker.support : Set X) :=
        fun u => hx ((actualContractionOriginalFieldMark_mem_support_iff f σ hσ t (φ x)).mp u)
      exact actualIdealDualContraction_fibre_eq_off_support σ.ker f t x y hEq hSupp
  rcases h with ⟨U, hU, hIso⟩ | ⟨B, _, u, w, v, ⟨x, hx⟩, ⟨D⟩⟩
  · left
    apply hInject
    intro x y hx hy
    let a := U.property.fromSpec
    let : IsIso (pullback.snd (c σ) a) := hIso
    have hAt : pullback.fst f t (s₀ k₀) = σ (t k₀) := by
      change (s₀ ≫ pullback.fst f t) k₀ = _
      rw [show s₀ ≫ pullback.fst f t = t ≫ σ from pullback.lift_fst _ _ _]
      rfl
    have hRange : pullback.fst f t (φ x) ∈ Set.range a := by
      rw [hx, hAt, U.property.range_fromSpec]
      exact hU
    exact actualContraction_fibre_eq_of_original_unchangedChart (c σ) f a t x y
      (hx.trans hy.symm) hRange
  · let : Etale v := D.baseEtale
    obtain ⟨b, hb, _⟩ := actualEtale_lift_algebraicallyClosedPoint v t x hx
    let ρ := (Spec.preimage b).hom
    have hb₀ : Spec.map (CommRingCat.ofHom ρ) = b := Spec.map_preimage _
    have hb' : Spec.map (CommRingCat.ofHom ρ) ≫ v = t := (congrArg (· ≫ v) hb₀).trans hb
    obtain ⟨a, j, d, w₀, ha, hj, hd, hL, hR, hw₀, hwfst, hwsnd, hOldNode, hStd, hMarkB⟩ :=
      actualCanonicalNodalComparison_fieldChange u w D ρ hb'
    let k := pullback.snd D.ground (pullback.fst D.node
      (Spec.map (CommRingCat.ofHom (originalCoefficientChange ρ u w))))
    let n := originalEtaleChartCoefficientChange ρ u w D.node
    let : Etale a := ha
    let : Etale j := hj
    let : Etale d := hd
    let : Etale D.node := D.nodeEtale
    let : Etale n := inferInstanceAs (Etale (originalEtaleChartCoefficientChange ρ u w D.node))
    have hs₁ : w₀ ≫ j = s₁ :=
      pullback.hom_ext (hwfst.trans (pullback.lift_fst _ _ _).symm)
        (hwsnd.trans (pullback.lift_snd _ _ _).symm)
    have hs₀ : (w₀ ≫ k) ≫ a = s₀ := by
      have hw : (w₀ ≫ k) ≫ a = (w₀ ≫ j) ≫ φ := by
        simpa only [Category.assoc] using congrArg (w₀ ≫ ·) hL.w.symm
      rw [hw]
      apply pullback.hom_ext
      · rw [Category.assoc, actualContractionBaseChange_fst, ← Category.assoc (w₀ ≫ j),
          hwfst, Category.assoc, hs]
        exact (pullback.lift_fst _ _ _).symm
      · rw [Category.assoc, actualContractionBaseChange_snd, hwsnd]
        exact (pullback.lift_snd _ _ _).symm
    classical
    by_cases hZero : ρ u = 0 ∧ ρ w = 0
    · right
      let e := actualMarkedIntrinsicExpansionIso u w
      have hLaurentB : (expandedCoefficientChange ρ u w) ((w₀ ≫ d) k₀) ∈
          Set.range (expandedMarkChart u w) := by
        let z := b k₀
        obtain ⟨l, hl⟩ := markedNodeIntrinsicLaurentOpen_lifts u w z
        have hBack : (markedNodeIntrinsicLaurentOpen u w ≫ e.hom) = expandedMarkChart u w := by
          change markedNodeIntrinsicLaurentOpen u w ≫ (actualMarkedIntrinsicExpansionIso u w).hom = _
          unfold markedNodeIntrinsicLaurentOpen actualMarkedIntrinsicExpansionIso
          simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
          exact (congrArg (expandedMarkChart u w ≫ ·) (expandedIncidenceProjIso u w).hom_inv_id).trans
            (Category.comp_id _)
        refine ⟨l, ?_⟩
        rw [← hBack]
        change e.hom (markedNodeIntrinsicLaurentOpen u w l) = _
        rw [hl]
        change (b ≫ markedNodeIntrinsicProjCanonicalMark u w ≫ e.hom) k₀ = _
        exact (congrArg (fun g : Spec (CommRingCat.of K) ⟶ expandedCurve u w => g k₀)
          (hMarkB.trans (congrArg (fun a => a ≫ markedNodeIntrinsicProjCanonicalMark u w ≫ e.hom) hb₀))).symm
      obtain ⟨l, hL₀⟩ := hLaurentB
      let W := (expandedMarkChart_coefficientChange_isPullback ρ u w).flip
      obtain ⟨m, hm, _⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := expandedCoefficientChange ρ u w) (g := expandedMarkChart u w) ((w₀ ≫ d) k₀) l hL₀.symm
      have hLaurent : (w₀ ≫ d) k₀ ∈ Set.range (expandedMarkChart (ρ u) (ρ w)) := by
        refine ⟨W.isoPullback.inv m, ?_⟩
        change (W.isoPullback.inv ≫ expandedMarkChart (ρ u) (ρ w)) m = _
        rwa [W.isoPullback_inv_fst]
      change Nonempty (ActualCanonicalExceptionalLine φ s₀ s₁)
      rw [← hs₁]
      exact exceptionalLine_of_specialized_comparison φ (ρ u) (ρ w) hZero.1 hZero.2
        a n j d k hL hR w₀ s₀ hs₀ hOldNode hStd hLaurent
    · left
      apply hInject
      intro z z' hz hz'
      let zA := k (w₀ k₀)
      have hA : a zA = s₀ k₀ := congrArg (fun g : Spec (CommRingCat.of K) ⟶ pullback f t => g k₀) hs₀
      have hN : n zA = (Spec.map (CommRingCat.ofHom (originalMark (ρ u) (ρ w)).toRingHom)) k₀ :=
        congrArg (fun g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (OriginalRing (ρ u) (ρ w))) => g k₀) hOldNode
      have hU : n zA ∈ originalNodePuncturedOpen (ρ u) (ρ w) := by
        rw [hN]
        exact standardOriginalMark_mem_punctured K (ρ u) (ρ w) (not_and_or.mp hZero)
      let : IsIso (contraction (ρ u) (ρ w) ∣_ originalNodePuncturedOpen (ρ u) (ρ w)) :=
        contraction_onPuncturedOpen_isIso (ρ u) (ρ w)
      exact actualContraction_eq_of_chart_singleton hL zA
        (fun x y => actualContraction_eq_of_cartesian_punctured hR _ zA hU x y)
        z z' (hz.trans hA.symm) (hz'.trans hA.symm)

end WP.AlgebraicGeometry.MarkedCurves
