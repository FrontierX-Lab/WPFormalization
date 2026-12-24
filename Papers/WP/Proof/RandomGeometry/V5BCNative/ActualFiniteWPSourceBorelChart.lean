import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSourceShapeChart
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeDomain
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinPSLDecoder
import Papers.WP.Proof.Local.WeilPetersson.MarkedChartSection

/-! The original moduli image of each strict shape is a Borel chart.
Both distinguished cusps are kept throughout the geometric injection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.CoreMarking
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.OpeningHead

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot

variable {Ψ : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry Ψ}
  {H : WP.External.HyperbolicCurveGeometry G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete}

set_option maxHeartbeats 1000000 in
-- The input domain, the source atlas, and the decoder use three actual coordinate systems.
/-- Each strict finite shape with at least two nonroot leaves embeds
measurably into the actual WP moduli, preserving all named positive
cusps and admitting a measurable inverse on its image. -/
theorem exists_actual_finite_wp_source_shape_borel_chart {s : Shape}
    (hc : ClassicalOrientedFiniteEndsMarking) (x : Coordinates s) (hx : StrictAdmissible 0 s x)
    (hN : 2 ≤ s.numLeaves)
    (inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩)))
    (R : @ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩ (inst x))
    (S : ∀ y : {y : Coordinates s // StrictAdmissible 0 s y},
      @ActualFiniteNormalizedRealization ⟨⟨s, y.val⟩, y.property⟩ (inst y.val))
    {hs : WP.Stable 0 (s.numLeaves + 2)} (W : ClassicalWPTypeSource B 0 (s.numLeaves + 2) hs) :
    ∃ f : {y : Coordinates s // StrictAdmissible 0 s y} →
        G.Moduli 0 (s.numLeaves + 2) (fun _ => 0),
      MeasurableEmbedding f ∧ ∀ y,
        let Γ := B.group 0 (s.numLeaves + 2) hs (f y)
        let Λ := (openingOldReference (S y).val).val
        ∃ a : PSL2, Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group ∧
          ∀ j : Fin (s.numLeaves + 2), ∃ b : Deck Λ,
            a * ((W.sourceCusps (f y)).peripheral.generator j : PSL2) * a⁻¹ =
              (b : PSL2) * ((S y).val.cusps.peripheral.generator j : PSL2) * (b : PSL2)⁻¹ := by
  obtain ⟨f,hf,hGeom⟩ := exists_actual_finite_wp_source_shape_chart hc x hx inst R S W
  refine ⟨f,?_,hGeom⟩
  have hI : Injective f := by
    intro y z h
    obtain ⟨a,ha,hA⟩ := hGeom y
    obtain ⟨b,hb,hB⟩ := hGeom z
    rw [←h] at hb hB
    let Γ := B.group 0 (s.numLeaves + 2) hs (f y)
    let C := W.sourceCusps (f y)
    let o : Fin (s.numLeaves + 2) := ⟨s.numLeaves + 1,by omega⟩
    have he := actual_finite_tree_eq_of_shared_marked_psl_surface
      (⟨⟨s,y.val⟩,y.property⟩ : StrictFiniteTree 0) ⟨⟨s,z.val⟩,z.property⟩
      (S y).val (S z).val hN hN Γ (C.peripheral.generator o) (C.peripheral.generator 0) a b
      ha hb (hA o) (hB o) (hA 0) (hB 0)
    apply Subtype.ext
    exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val he)).2
  let : PolishSpace {y : Coordinates s // StrictAdmissible 0 s y} :=
    (isOpen_actual_finite_strict_shape s (by norm_num : (0 : ℝ) ≤ 0)).polishSpace
  let : MeasurableSpace.CountablySeparated (UnmarkedClass W.referencePeripheral) :=
    countablySeparated_unmarked_of_charts W.referencePeripheral W.markingAction W.fn W.moduli
      W.charts
  have hEmb : MeasurableEmbedding (W.moduli.symm ∘ f) :=
    (W.moduli.symm.measurable.comp hf).measurableEmbedding (W.moduli.symm.injective.comp hI)
  have hBack : (W.moduli : UnmarkedClass W.referencePeripheral → _) ∘ (W.moduli.symm ∘ f) = f :=
    funext fun y => W.moduli.apply_symm_apply (f y)
  exact hBack ▸ W.moduli.measurableEmbedding.comp hEmb

end WP.V5.Brownian.BC.FiniteForestGeometry
