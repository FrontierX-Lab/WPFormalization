import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCanonicalPieces
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicM1Reduction

/-! Q.5 from the pointwise Lemma M.1 on the original finite-cut pieces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.EndpointCuts

open Set Filter MeasureTheory WP.External WP.V5.DenseGeometry WP.V5.EndpointWaists
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut WP.V5.Stage1.FermiCollar
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Spectral.RelativeGeodesic WP.RandomGeometry.PlanarCut
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

universe u v w z

private def componentEquivOfHomeomorph {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e.symm (e x)) = ConnectedComponents.mk x
    rw [e.symm_apply_apply]
  right_inv c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e (e.symm y)) = ConnectedComponents.mk y
    rw [e.apply_symm_apply]

set_option maxHeartbeats 1000000 in
-- Component data are represented in the ambient paper universes via ULift.
/-- Every internal common-boundary cut in the native model has the same
ratio in the lifted source piece, with the same side areas and periods. -/
theorem source_piece_internal_infimum_le
    (B : BorderedGeometry.{u, v}) (hcomplete : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface))
    (P₀ : letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      IntrinsicPiece (CompleteFiniteType.completeBorderedGeometry l.group
        (source_lift_finite_area B.surface hcomplete l))) :
    internalCommonBoundaryInfimum (WP.V5.Stage1.IntrinsicULift.sourcePiece B hcomplete l P₀) ≤
      internalCommonBoundaryInfimum P₀ := by
  let Q := WP.V5.Stage1.IntrinsicULift.sourcePiece B hcomplete l P₀
  let E : P₀.model.surface.Point ≃ₜ Q.model.surface.Point := Homeomorph.ulift.symm
  apply le_sInf
  rintro _ ⟨m, hm, β, hsimple, hdisjoint, hinterior, htwo, hfront, rfl⟩
  let β' : Fin m → Q.model.curves.Primitive := fun i => ULift.up (β i)
  have htrace (i : Fin m) :
      Q.model.curves.trace (β' i) = E '' P₀.model.curves.trace (β i) :=
    WP.V5.Stage1.IntrinsicULift.liftCurves_trace P₀.model.curves (β i)
  have hmem (x : P₀.model.surface.Point) :
      x ∈ internalPruningComplement P₀ β ↔ E x ∈ internalPruningComplement Q β' := by
    constructor
    · intro hx i hi
      rw [htrace] at hi
      obtain ⟨p, hp, hEq⟩ := hi
      exact hx i (E.injective hEq ▸ hp)
    · intro hx i hi
      apply hx i
      rw [htrace]
      exact mem_image_of_mem E hi
  let EC : internalPruningComplement P₀ β ≃ₜ internalPruningComplement Q β' := E.subtype hmem
  let e := componentEquivOfHomeomorph EC
  have hside (c : ConnectedComponents (internalPruningComplement P₀ β)) :
      internalPruningSide Q β' (e c) = E '' internalPruningSide P₀ β c := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(EC.symm p).val, ⟨EC.symm p, ?_, rfl⟩, ?_⟩
      · apply e.injective
        change ConnectedComponents.mk (EC (EC.symm p)) = e c
        rw [EC.apply_symm_apply]
        exact hp
      · change (EC (EC.symm p)).val = p.val
        rw [EC.apply_symm_apply]
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨EC p, ?_, rfl⟩
      change e (ConnectedComponents.mk p) = e c
      exact congrArg e hp
  have harea (c : ConnectedComponents (internalPruningComplement P₀ β)) :
      Q.model.surface.area (internalPruningSide Q β' (e c)) =
        P₀.model.surface.area (internalPruningSide P₀ β c) := by
    rw [hside]
    exact WP.V5.Stage1.IntrinsicULift.sourcePiece_model_area_image
      B hcomplete l P₀ (internalPruningSide P₀ β c)
  have hmin :
      (⨅ c, Q.model.surface.area (internalPruningSide Q β' c)) =
        ⨅ c, P₀.model.surface.area (internalPruningSide P₀ β c) := by
    apply le_antisymm <;> apply le_iInf <;> intro c
    · exact (iInf_le _ (e c)).trans_eq (harea c)
    · obtain ⟨d, rfl⟩ := e.surjective c
      exact (iInf_le _ d).trans_eq (harea d).symm
  apply sInf_le
  refine ⟨m, hm, β', ?_, ?_, ?_, (Nat.card_congr e).symm.trans htwo, ?_, ?_⟩
  · intro i t ht s hs he
    exact hsimple i ht hs (ULift.up_injective he)
  · intro i j hij
    rw [htrace, htrace]
    exact Set.disjoint_image_of_injective E.injective (hdisjoint i j hij)
  · intro i
    have hInterior : intrinsicInterior Q.model = E '' intrinsicInterior P₀.model :=
      WP.V5.Stage1.IntrinsicULift.liftInterior P₀.model
    rw [htrace, hInterior]
    exact image_mono (hinterior i)
  · intro i c
    obtain ⟨d, rfl⟩ := e.surjective c
    rw [htrace, hside, ← E.image_frontier]
    exact image_mono (hfront i d)
  · rw [hmin]
    rfl

/-- The already stated finite-cut M.1 contract on the original source
models and their actual SL lifts. -/
def SourceFiniteCutM1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) : Prop :=
  ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx

set_option maxHeartbeats 3000000 in
/-- Apply the geometric-to-Neumann clause of M.1 on the same original
finite-cut domain. Both the ratios and boundary lengths come from the
canonical lifted intrinsic piece, including its transported area. -/
theorem source_piece_neumann_gap_of_finiteCut_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (hm1 : SourceFiniteCutM1 A T AC)
    {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
    (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
    (l : SL2Lift (sourceDeck (A.model g n X).surface)) :
    let B := A.model g n X
    let hcomplete := AC.complete_domain g n X
    letI : DiscreteTopology l.group := source_lift_discrete B.surface l
    letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
    let F₀ := physicalCut A X f
    let F := cutClasses B.surface hcomplete B.curves l F₀
    ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F) (δ u : ℝ),
      0 < δ → δ ≤ 2 * Real.arsinh 1 → u ∈ Ioc (0 : ℝ) 1 →
      let Q := WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece B hcomplete l F₀
        (physicalCut_simple A T AC o X f ho) (physicalCut_disjoint A T AC o X f ho) x hx
      (∀ k, Q.model.curves.length (Q.boundary.curve k) ≤ δ) →
      ENNReal.ofReal u ≤ internalCommonBoundaryInfimum Q →
      originalNeumannVarianceGap (pieceGroup l.group F x)
        (pieceDomain l.group F x) (pieceDomain_interior_nonempty l.group F x hx) (u ^ 2 / 144) := by
  intro B hcomplete F₀ F x hx δ u hδ hcollar hu Q hshort hRatio
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  let hs₀ := physicalCut_simple A T AC o X f ho
  let hd₀ := physicalCut_disjoint A T AC o X f ho
  let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
    B.curves l F₀ hs₀
  let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
    B.curves l F₀ hd₀
  let hf := source_lift_finite_area B.surface hcomplete l
  have hBoundary : NativeBoundaryShort l.group F hs hd x hx δ :=
    (nativeBoundaryShort_iff_intrinsic_lengths l.group hf F hs hd x hx δ).mpr hshort
  have hH : ENNReal.ofReal u ≤ nativeInternalInfimum l.group hf F hs hd x hx :=
    hRatio.trans (source_piece_internal_infimum_le B hcomplete l _)
  exact ((hm1 o f ho l x hx) δ hδ hBoundary).2 hcollar u hu hH

set_option maxHeartbeats 3000000 in
-- The native source is the same in the local relative estimates and the event.
/-- The pointwise M.1 gap implication applies to every canonical piece
on the same original WP event from Q.1–Q.4. This theorem records that
paper-internal dependency explicitly. -/
theorem pruning_neumann_gaps_from_finiteCut_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / gs i) atTop atTop)
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) :
    let K := fun i => qWaistCutoff (gs i) (ns i) C₁
    let δ := fun i => qPruningLength (ns i)
    let gamma := fun i => (c ^ 2 / (144 * C₁ ^ 2)) *
      (denseEpsilon (gs i) (ns i) ^ 2 / Real.log ((ns i : ℝ) + 2) ^ 4)
    ∃ E : (i : ℕ) → Set (G.Moduli (gs i) (ns i) (fun _ => 0)),
      (∀ i, MeasurableSet (E i)) ∧
      Tendsto (fun i => wpProbability G (gs i) (ns i) (E i)) atTop (nhds 0) ∧
      ∀ᶠ i in atTop, gamma i ∈ Ioc 0 1 ∧
        ∀ X ∉ E i,
          ∃ (r : ℕ) (f : Fin r → H.Primitive (gs i) (ns i) X)
            (o : T.Orbit (gs i) (ns i) r) (ho : T.orbitMem o X f)
            (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components)),
            let R := Cuts.cut o X f ho
            (∀ γ, γ ∈ pruningWaists X (δ i) ↔ γ ∈ range f) ∧
            (graph (T.cut o)).IsTree ∧
            (R.piece root).model.genus = gs i ∧
            (∀ v (p : (graph (T.cut o)).Walk root v), p.IsPath →
              (p.length : ℝ) ≤ C₀ * Real.log ((ns i : ℝ) + 2)) ∧
            (∀ e, (T.cut o).IsSide e (side e) ∧ (T.cut o).SideGenus (side e) 0 ∧
              root ∉ side e) ∧
            (∀ e, (∑ j ∈ side e, (R.piece j).model.surface.area univ) ≤
              ENNReal.ofReal (2 * Real.pi * K i)) ∧
            ∀ (l : SL2Lift (sourceDeck (A.model (gs i) (ns i) X).surface)),
              let B := A.model (gs i) (ns i) X
              let hcomplete := AC.complete_domain (gs i) (ns i) X
              letI : DiscreteTopology l.group := source_lift_discrete B.surface l
              letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
              let F₀ := physicalCut A X f
              let F := cutClasses B.surface hcomplete B.curves l F₀
              ∃ (base : Fin (T.cut o).components → ℍ)
                (hbase : ∀ j, base j ∈ cutOpen l.group F),
                (∀ j, sourceImage B hcomplete l F (base j) = pruningPieceInterior R j) ∧
                ∀ j, originalNeumannVarianceGap (pieceGroup l.group F (base j))
                  (pieceDomain l.group F (base j))
                  (pieceDomain_interior_nonempty l.group F (base j) (hbase j)) (gamma i) := by
  obtain ⟨E, hE, hlim, hgood⟩ :=
    pruning_canonical_pieces_internal_ratio_high_probability A T AC Cuts C MI RG
      gs ns hg hd C₀ C₁ c hC₀ hC₁ hc hcδ
  refine ⟨E, hE, hlim, ?_⟩
  filter_upwards [hgood] with i hi
  have hgamma : qWaistRatio (gs i) (ns i) C₁ c ^ 2 / 144 ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨div_pos (sq_pos_of_pos hi.1.1) (by norm_num), ?_⟩
    have hsq : qWaistRatio (gs i) (ns i) C₁ c ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ hi.1.1.le hi.1.2 2
    linarith only [hsq]
  rw [(qWaistRatio_gap_normalization (gs i) (ns i) C₁ c).2] at hgamma
  refine ⟨hgamma, ?_⟩
  intro X hX
  obtain ⟨r, f, o, ho, root, side, hfamily, htree, hroot, hdepth, hsides, hbranch, hnative⟩ :=
    hi.2.2 X hX
  refine ⟨r, f, o, ho, root, side, hfamily, htree, hroot, hdepth, hsides, hbranch, ?_⟩
  intro l
  obtain ⟨base, hbase, hY, hshort⟩ := hnative l
  refine ⟨base, hbase, hY, fun j => ?_⟩
  have hgap := source_piece_neumann_gap_of_finiteCut_m1 A T AC hm1 o f ho l (base j) (hbase j)
    _ _ hi.2.1.1 hi.2.1.2 hi.1 (hshort j).1 (hshort j).2
  rw [(qWaistRatio_gap_normalization (gs i) (ns i) C₁ c).2] at hgap
  exact hgap

end WP.V5.EndpointCuts
