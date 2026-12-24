import Papers.WP.Proof.Local.DisjointCarriers.MeasuredInverse
import Papers.WP.Proof.Local.DisjointCarriers.Regluing
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedWPChildFibreOriginalChildren
import Papers.WP.Proof.Spectral.Huang.ActualPairCut.Values
import Papers.WP.Proof.Spectral.Huang.ActualPairCut.Source

/-! Two filled children detected on the same WP product come from one
physical cut, with the original labelled child identifications and the
actual nonsimple carriers recovered on that surface. This works on each
prescribed tuple and on the support of an invariant WP integral. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.Stage1.DisjointCarriers
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.AHPairCut WP.V5.ReindexedCut WP.V5.Stage1
open WP.V5.Local.BorderedWP WP.V5.CutOrbital
open WP.Geometry.HyperbolicCusps

private theorem filled_primitive_of_pieceOrbital_ne_zero
    {B : BorderedGeometry.{u,v}} (Q : IntrinsicPiece B)
    (f : ℝ→ℝ) (T : ℝ) (hOrb : pieceOrbital Q f T ≠ 0) :
    ∃ α ∈ Q.model.curves.short T, FullFilling Q.model Q.boundary α := by
  by_contra! hNone
  have hEmpty : (Q.model.curves.short T).filter (FullFilling Q.model Q.boundary)=∅ :=
    Finset.filter_eq_empty_iff.mpr hNone
  exact hOrb (by rw [pieceOrbital,hEmpty,Finset.sum_empty])

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ) (Mcap : ℕ)
  (beta : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

include N in
/-- For every positive invariant WP test of the two-root filling product,
the same marked physical cut contains both filling primitives. Its child
moduli correspond on every vertex and its projected primitives recover
their disjoint normalized carriers in the original ambient surface. -/
theorem original_pair_wp_positive_fibre_recovers_carriers
    (hg : WP.Stable g n) (hLabels : SourceLabelsAgree A hcA beta W₀ hg)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑c,D.genus c)+r+1=g+D.components) :
    ∃ (F : ∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W₀ D st c→ℝ)
      (K : ∀p:ActualPoint A hcA beta D W, PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val),
      ∀ (f q : ℝ→ℝ) (T S B C : ℝ), HuangTest f T B → HuangTest q S C →
      ∀ Ψ : CutModuli (W0:=W₀) (D:=D) Slices st → ℝ≥0∞,
        Measurable Ψ → InvariantObservable W₀ Slices D st Ψ →
        0 < (∫⁻ x : PositiveLengths r in {x | ∀ e, x.val e≤W},
          (∫⁻Y : PieceTuple (G:=G) D x.val,
            Ψ ⟨x,Y⟩ * ENNReal.ofReal (pairCutOrbitalSum W₀ Slices D st F Mcap f q T S ⟨x,Y⟩)
              ∂pieceWP (G:=G) D x.val) * ∏e, ENNReal.ofReal (x.val e) ∂positiveLengthMeasure) →
        ∃ (p : ActualPoint A hcA beta D W)
          (a : MulticurveCutData.Isomorphism (actualDescriptor A hcA beta D W p) D)
          (roots : Fin 2→Fin (actualDescriptor A hcA beta D W p).components),
          (∀c, ReindexedPieceIdentification A hcA beta D W W₀ Slices st p a c (K p (a.vertexEquiv c))) ∧
          0 < Ψ (decode A hcA beta D W W₀ Slices st K p) ∧
          PairCutCover.Eligible (actualDescriptor A hcA beta D W p) Mcap roots ∧
          let Q := actualPiece A hcA beta D W p
          ∃ (α : (Q (roots 0)).model.curves.Primitive) (δ : (Q (roots 1)).model.curves.Primitive),
            α ∈ (Q (roots 0)).model.curves.short T ∧ δ ∈ (Q (roots 1)).model.curves.short S ∧
            FullFilling (Q (roots 0)).model (Q (roots 0)).boundary α ∧
            FullFilling (Q (roots 1)).model (Q (roots 1)).boundary δ ∧
            let Y := A.model g n p.1
            let l := chosenSourceLift Y.surface
            let γ₀ := (Q (roots 0)).primitiveProjection α
            let γ₁ := (Q (roots 1)).primitiveProjection δ
            ∃ (hγ₀ : ¬SimpleTrace Y γ₀) (hγ₁ : ¬SimpleTrace Y γ₁),
              (nonsimpleCarrierImage Y (hcA g n p.1) l γ₀ hγ₀).val =
                (Q (roots 0)).point '' intrinsicInterior (Q (roots 0)).model ∧
              (nonsimpleCarrierImage Y (hcA g n p.1) l γ₁ hγ₁).val =
                (Q (roots 1)).point '' intrinsicInterior (Q (roots 1)).model ∧
              Disjoint (Y.curves.trace γ₀) (Y.curves.trace γ₁) := by
  obtain ⟨F,hF,hPair⟩ := exists_actual_invariant_pair_orbital W₀ Slices M N D st
  obtain ⟨K,hK,hLaw⟩ := actual_genuine_child_integration A hcA W₀ Slices D W beta st
    hg hLabels h11 h20 hConn hEuler
  refine ⟨F,K,?_⟩
  intro f q T S B C hf hq Ψ hMeas hInv hPos
  let V t := ENNReal.ofReal (pairCutOrbitalSum W₀ Slices D st F Mcap f q T S t)
  let Obs t := Ψ t * V t
  have hv := hPair Mcap f q T S B C hf hq
  have hObs : Measurable Obs := hMeas.mul hv.2.1
  have hObsInv : InvariantObservable W₀ Slices D st Obs := by
    intro t u hRel
    exact congrArg₂ (· * ·) (hInv t u hRel) (hv.2.2.1 t u hRel)
  obtain ⟨p,hObsP⟩ := positive_wp_cut_test_has_actual_parameter A hcA W₀ Slices D W beta st K hLaw
    Obs hObs hObsInv hPos
  let t := decode A hcA beta D W W₀ Slices st K p
  change 0 < Ψ t * V t at hObsP
  have hΨP : 0 < Ψ t := pos_iff_ne_zero.mpr (fun hZ => hObsP.ne' (by rw [hZ,zero_mul]))
  have hVP : 0 < V t := pos_iff_ne_zero.mpr (fun hZ => hObsP.ne' (by rw [hZ,mul_zero]))
  have hActual := pair_value_is_actual A hcA W₀ Slices M N D W beta st F
    (fun c hp=>(hF c).2.2 hp |>.1) (fun c hp=>(hF c).2.2 hp |>.2) K hK p hConn Mcap f q T S
  let Q := actualPiece A hcA beta D W p
  have hr : ∃ roots : Fin 2→Fin (actualDescriptor A hcA beta D W p).components,
      PairCutCover.Eligible (actualDescriptor A hcA beta D W p) Mcap roots ∧
        pieceOrbital (Q (roots 0)) f T * pieceOrbital (Q (roots 1)) q S ≠ 0 := by
    by_contra! hNone
    have hZero : (∑roots : Fin 2→Fin (actualDescriptor A hcA beta D W p).components,
        if PairCutCover.Eligible (actualDescriptor A hcA beta D W p) Mcap roots then
          pieceOrbital (Q (roots 0)) f T * pieceOrbital (Q (roots 1)) q S else 0)=0 := by
      apply Finset.sum_eq_zero
      intro roots _
      split_ifs with hE
      · exact hNone roots hE
      · rfl
    change 0 < ENNReal.ofReal (pairCutOrbitalSum W₀ Slices D st F Mcap f q T S
      ⟨actualLengths A hcA beta D W p,K p⟩) at hVP
    rw [hActual,hZero,ENNReal.ofReal_zero] at hVP
    exact (lt_irrefl (0:ℝ≥0∞)) hVP
  obtain ⟨roots,hEligible,hProd⟩ := hr
  obtain ⟨α,hα,hFillα⟩ := filled_primitive_of_pieceOrbital_ne_zero (Q (roots 0)) f T
    (fun h => hProd (by rw [h,zero_mul]))
  obtain ⟨δ,hδ,hFillδ⟩ := filled_primitive_of_pieceOrbital_ne_zero (Q (roots 1)) q S
    (fun h => hProd (by rw [h,mul_zero]))
  obtain ⟨a,hID⟩ := hK p
  refine ⟨p,a,roots,hID,hΨP,hEligible,α,δ,hα,hδ,hFillα,hFillδ,?_⟩
  let Y := A.model g n p.1
  let hc := hcA g n p.1
  let l := chosenSourceLift Y.surface
  let σ := p.2.val
  let kappa := nativeTuple Y hc l σ
  have hDistinct : roots 0 ≠ roots 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (hEligible.1 h)
  exact actual_joint_cut_filled_children_recover_carriers W₀ Y hc (SB.regularity g n hg p.1) l
    (beta p.1) kappa (nativeTuple_injective Y hc l σ) (nativeTuple_simple Y hc l σ)
    (nativeTuple_disjoint Y hc l σ) (roots 0) (roots 1) hDistinct α δ hFillα hFillδ


include N in
/-- At any prescribed original WP tuple and sewing phases, the two
selected nonzero filling-orbital values give two filled children in that
same ordered cut. Their projected primitives recover the two normalized
carrier interiors in the physical metric regluing. -/
theorem original_pair_wp_prescribed_fibre_recovers_carriers
    (hg : WP.Stable g n) (hLabels : SourceLabelsAgree A hcA beta W₀ hg)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    ∃ F : ∀ c : Fin D.components, (ℝ → ℝ) → ℝ → PieceTotal W₀ D st c → ℝ,
      (∀ c (f : ℝ → ℝ) (T B : ℝ), HuangTest f T B → Measurable (F c f T)) ∧
      ∀ (x : PositiveLengths r), (∀ e, x.val e ≤ W) → ∀ (_τ : Fin r → ℝ)
        (Y : PieceTuple (G := G) D x.val) (roots : Fin 2 → Fin D.components),
        PairCutCover.Eligible D Mcap roots →
        ∀ (f q : ℝ → ℝ) (T U : ℝ),
          let value (i : Fin D.components) (f₀ : ℝ → ℝ) (T₀ : ℝ) :=
            F i f₀ T₀ (moduliSlice (pieceReference W₀ D st i) (cutLengthFace D x i)
              (((Slices.typeSource _ _ (st i)).toOriginal _
                (cutLengthFace D x i).nonnegative).symm (Y i)))
          value (roots 0) f T ≠ 0 → value (roots 1) q U ≠ 0 →
          ∃ (p : ActualPoint A hcA beta D W)
            (a : (actualDescriptor A hcA beta D W p).Isomorphism D)
            (hx : actualLengths A hcA beta D W p = x),
            (∀ c, ReindexedPieceIdentification A hcA beta D W W₀ Slices st p a c
              ((hx.symm ▸ Y) (a.vertexEquiv c))) ∧
            let c := a.vertexEquiv.symm (roots 0)
            let d := a.vertexEquiv.symm (roots 1)
            let Q := actualPiece A hcA beta D W p
            let B := A.model g n p.1
            let hc := hcA g n p.1
            let l := chosenSourceLift B.surface
            let κ := nativeTuple B hc l p.2.val
            let hi := nativeTuple_injective B hc l p.2.val
            let hs := nativeTuple_simple B hc l p.2.val
            let hd := nativeTuple_disjoint B hc l p.2.val
            let E := actualCutRegluingIsometry B hc l (beta p.1) κ hi hs hd
            ∃ (α : (Q c).model.curves.Primitive) (δ : (Q d).model.curves.Primitive),
              α ∈ (Q c).model.curves.short T ∧ δ ∈ (Q d).model.curves.short U ∧
              FullFilling (Q c).model (Q c).boundary α ∧ FullFilling (Q d).model (Q d).boundary δ ∧
              let γ := (Q c).primitiveProjection α
              let ε := (Q d).primitiveProjection δ
              ∃ (hγ : ¬ SimpleTrace B γ) (hε : ¬ SimpleTrace B ε),
                E '' (actualRegluedPiecePoint B hc l (beta p.1) κ hi hs hd c ''
                  intrinsicInterior (Q c).model) = (nonsimpleCarrierImage B hc l γ hγ).val ∧
                E '' (actualRegluedPiecePoint B hc l (beta p.1) κ hi hs hd d ''
                  intrinsicInterior (Q d).model) = (nonsimpleCarrierImage B hc l ε hε).val ∧
                Disjoint (B.curves.trace γ) (B.curves.trace ε) := by
  obtain ⟨F,hF⟩ := exists_cut_component_orbitals W₀ Slices M N D st
  refine ⟨F,fun c => (hF c).2.1,?_⟩
  intro x hW τ Y roots hRoot f q T U value h0 h1
  obtain ⟨root,_⟩ := hConn.1
  obtain ⟨p,a,hx,hID⟩ := exists_original_wp_window_with_reindexed_children_of_original_children
    A hcA W₀ Slices D st hg beta hLabels hConn hEuler root x τ W hW Y
  subst x
  let c := a.vertexEquiv.symm (roots 0)
  let d := a.vertexEquiv.symm (roots 1)
  let Q := actualPiece A hcA beta D W p
  have hExterior := PairSlots.connected_pair_roots_have_exterior D hConn roots hRoot.1
  have hPos (i : Fin 2) : ∃ j, j ∉ zeroSlots D (roots i) := by
    obtain ⟨e,_⟩ := hExterior i
    exact (positive_slot_iff_halfside D (roots i)).mpr ⟨e.val,e.property⟩
  have hValue (i : Fin 2) (f₀ : ℝ → ℝ) (T₀ : ℝ) :
      value (roots i) f₀ T₀ = pieceOrbital (Q (a.vertexEquiv.symm (roots i))) f₀ T₀ := by
    let j := a.vertexEquiv.symm (roots i)
    have hAt : a.vertexEquiv j = roots i := a.vertexEquiv.apply_symm_apply _
    have hPositive : ∃ k, k ∉ zeroSlots D (a.vertexEquiv j) := by
      rw [hAt]
      exact hPos i
    have h := WP.V5.CutOrbitalIntegration.component_value_is_actual_orbital A hcA W₀ Slices
      M N D W beta st F (fun b hb => ((hF b).2.2 hb).1) (fun b hb => ((hF b).2.2 hb).2)
      p a j (Y (a.vertexEquiv j)) (hID j) hPositive f₀ T₀
    change value (a.vertexEquiv j) f₀ T₀ = pieceOrbital (Q j) f₀ T₀ at h
    simpa only [j,Equiv.apply_symm_apply] using h
  obtain ⟨α,hα,hFillα⟩ := filled_primitive_of_pieceOrbital_ne_zero (Q c) f T
    (fun h => h0 ((hValue 0 f T).trans h))
  obtain ⟨δ,hδ,hFillδ⟩ := filled_primitive_of_pieceOrbital_ne_zero (Q d) q U
    (fun h => h1 ((hValue 1 q U).trans h))
  refine ⟨p,a,rfl,hID,α,δ,hα,hδ,hFillα,hFillδ,?_⟩
  have hDistinct : c ≠ d := fun h => Fin.zero_ne_one (hRoot.1 (a.vertexEquiv.symm.injective h))
  let B := A.model g n p.1
  let hc := hcA g n p.1
  let l := chosenSourceLift B.surface
  let σ := p.2.val
  exact actual_regluing_recovers_both_carrier_interiors B hc l (beta p.1)
    (nativeTuple B hc l σ) (nativeTuple_injective B hc l σ)
    (nativeTuple_simple B hc l σ) (nativeTuple_disjoint B hc l σ)
    W₀ (SB.regularity g n hg p.1) c d hDistinct α δ hFillα hFillδ

end WP.V5.Stage1.DisjointCarriers
