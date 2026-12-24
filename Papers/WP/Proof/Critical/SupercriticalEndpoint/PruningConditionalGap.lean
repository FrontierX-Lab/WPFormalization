import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCanonicalPieces
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNeumannGap

/-! Assemble the original exceptional event and the full-form Neumann gap
using the two local inputs from M.1 on each specified native piece. -/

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

set_option maxHeartbeats 3000000 in
-- The native source is the same in the local relative estimates and the event.
/-- The two local inputs are the relative geometric comparison against the
actual internal infimum and the compact real weak variance inequality at
the same coefficient. From them, the original good event gives the full
Neumann-form bound simultaneously on the canonical domains of all pieces. -/
theorem pruning_neumann_gaps_from_relative_estimates
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hrelative : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        let Q := WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece B hcomplete l F₀
          (physicalCut_simple A T AC o X f ho) (physicalCut_disjoint A T AC o X f ho) x hx
        ∀ δ, δ ∈ Ioc 0 (2 * Real.arsinh 1) →
          (∀ j, Q.model.curves.length (Q.boundary.curve j) ≤ δ) →
          ∃ hN : ℝ≥0∞,
            relativeBound (ENNReal.ofReal (1 + δ / (2 * Real.arsinh (1 / Real.sinh (δ / 2)))))
              (internalCommonBoundaryInfimum Q) ≤ hN ∧
            CompactRealWeakVarianceBound (pieceGroup l.group F x) (pieceDomain l.group F x)
              (pieceDomain_interior_nonempty l.group F x hx) (hN ^ (2 : ℕ) / 4))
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
  let B := A.model (gs i) (ns i) X
  let hcomplete := AC.complete_domain (gs i) (ns i) X
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  let F₀ := physicalCut A X f
  let F := cutClasses B.surface hcomplete B.curves l F₀
  let hs₀ := physicalCut_simple A T AC o X f ho
  let hd₀ := physicalCut_disjoint A T AC o X f ho
  let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
    B.curves l F₀ hs₀
  let hd' := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
    B.curves l F₀ hd₀
  obtain ⟨hN, hcmp, hcompact⟩ := hrelative o f ho l (base j) (hbase j)
    (qPruningLength (ns i)) hi.2.1 (hshort j).1
  exact finiteCut_q5_neumann_gap_of_relative_estimates l.group
    (source_lift_finite_area B.surface hcomplete l) F hs hd' (base j) (hbase j)
    (gs i) (ns i) C₁ c hi.1 hi.2.1 _ hN (hshort j).2 hcmp hcompact

end WP.V5.EndpointCuts
