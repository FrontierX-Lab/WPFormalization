import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapNestedAwayMass

/-! The untrimmed numerator is the exact Gauss–Bonnet label on the
same interior primitive of the same valued WP cap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance capFullAwayAreaDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance capFullAwayAreaFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "R" => Cuts.cut o X κ ho

/-- The actual nested inner shore has the exact full area which appears
in the normalized fixed-positive attachment sum. -/
theorem native_cap_nested_full_away_area_eq_original_cusp_count
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      ((R).piece c).point '' intrinsicInterior ((R).piece c).model)
    (i j : Fin r) (hij : i ≠ j)
    (U V : Finset (Fin (T.cut o).components)) (hU : (T.cut o).IsSide i U)
    (hV : (T.cut o).IsSide j V) (hPlanar : (T.cut o).SideGenus V 0) (hVU : V ⊆ U)
    (o' : T.Orbit g n 1) (ho' : T.orbitMem o' X (fun _ => κ j))
    {Bcap : BorderedGeometry.{u,w}} {Γ : SurfaceGroup}
    (lCap : SL2Lift (Deck Γ)) (C : CoreCoordinateRealization Bcap.surface Γ)
    (γ : Bcap.curves.Primitive) (hs : SimpleTrace Bcap γ)
    (f : Bcap.surface.Point → (B).surface.Point) (hf : IsEmbedding f)
    (hRange : range f = pruningBlock R U)
    (hμ : MeasurePreserving f Bcap.surface.area
      ((B).surface.area.restrict (pruningBlock R U \ pruningTrace A κ i)))
    (hTrace : f ⁻¹' pruningTrace A κ j = Bcap.curves.trace γ)
    (q : Bcap.surface.Point) (hRoot : f q ∈ pruningTrace A κ i) :
    (Bcap.surface.area ((Bcap.curves.trace γ)ᶜ \ connectedComponentIn (Bcap.curves.trace γ)ᶜ q)).toReal =
      2 * Real.pi * ((((T.cut o).cuspSet V).card : ℝ) - 1) := by
  let φ := sourceIsometry (B).surface hc l
  let K := complement l.group F
  let W := (Bcap.curves.trace γ)ᶜ \ connectedComponentIn (Bcap.curves.trace γ)ᶜ q
  have hTraceMeas := (MarkedCut.cutTrace_closed l.group F).measurableSet
  have hTraceNull := MarkedCut.cutTrace_area_zero l.group F
  have hK : MeasurableSet K := hTraceMeas.compl
  have hEq := native_cap_nested_away_mask_area_eq_original_branch A T AC Cuts o X κ ho l p hp hY
    i j hij U V hU hV hVU o' ho' lCap C γ hs f hf hRange hμ hTrace q hRoot K hK subset_rfl
  have hCutMeas : MeasurableSet (φ '' cutTrace l.group F) :=
    φ.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hTraceMeas
  have hCutNull : (B).surface.area (φ '' cutTrace l.group F) = 0 := by
    have hφ := (sourceIsometry_area (B).surface hc l).measure_preimage hCutMeas.nullMeasurableSet
    change OrbitSurface.area l.group (φ ⁻¹' (φ '' cutTrace l.group F)) = _ at hφ
    rw [preimage_image_eq _ φ.injective,hTraceNull] at hφ
    exact hφ.symm
  have hMaskCompl : (φ '' K)ᶜ = φ '' cutTrace l.group F := by
    change (φ.toEquiv '' (cutTrace l.group F)ᶜ)ᶜ = φ.toEquiv '' cutTrace l.group F
    rw [φ.toEquiv.image_compl,compl_compl]
  have hMaskNull : Bcap.surface.area ((f ⁻¹' (φ '' K))ᶜ) = 0 := by
    rw [←preimage_compl,hMaskCompl,hμ.measure_preimage hCutMeas.nullMeasurableSet]
    exact le_antisymm ((Measure.restrict_le_self _).trans_eq hCutNull) zero_le
  have hCutMask : (f ⁻¹' (φ '' K)) ∩ W = W \ (f ⁻¹' (φ '' K))ᶜ := by
    ext y
    simp only [mem_inter_iff,mem_sdiff,mem_compl_iff,not_not,and_comm]
  change (Bcap.surface.area ((f ⁻¹' (φ '' K)) ∩ W)).toReal =
    nativeSideMass A T AC o X κ l p V K at hEq
  rw [hCutMask,measure_sdiff_null hMaskNull] at hEq
  have hFine (a : Fin (T.cut o).components) :
      let μ := canonicalArea (pieceGroup l.group F (p a)) (pieceDomain l.group F (p a))
      let m := closedPieceAmbientMap l.group F (p a)
      μ (m ⁻¹' K) = μ univ := by
    intro μ m
    have hm := actual_closed_cut_measurePreserving l.group F (p a) (hp a)
    have hNull : μ (m ⁻¹' cutTrace l.group F) = 0 := by
      rw [hm.measure_preimage hTraceMeas.nullMeasurableSet]
      exact le_antisymm ((Measure.restrict_le_self _).trans_eq hTraceNull) zero_le
    change μ (m ⁻¹' (cutTrace l.group F)ᶜ) = _
    rw [preimage_compl,compl_eq_univ_sdiff]
    exact measure_sdiff_null hNull
  have hMass : nativeSideMass A T AC o X κ l p V K =
      (∑ a ∈ V, canonicalArea (pieceGroup l.group F (p a)) (pieceDomain l.group F (p a)) univ).toReal := by
    unfold nativeSideMass
    exact congrArg ENNReal.toReal (Finset.sum_congr rfl (fun a _ => hFine a))
  have hBranch := (WP.V5.Stage1.SourceBranchArea.original_native_planar_branch_area A T AC Cuts o X κ ho l
    p hp hY j V hV hPlanar).1
  have hCard : (2 : ℝ) ≤ (((T.cut o).cuspSet V).card : ℝ) := by
    have hCap := LogCuspBudget.planar_side_vertex_budget (T.cut o) (T.cut_stable o) j V hV hPlanar
    have hPos := Finset.card_pos.mpr hV.1
    exact_mod_cast (show 2 ≤ ((T.cut o).cuspSet V).card by omega)
  rw [hEq,hMass,hBranch,ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith))]

end WP.V5.Stage1.PruningAttachment
