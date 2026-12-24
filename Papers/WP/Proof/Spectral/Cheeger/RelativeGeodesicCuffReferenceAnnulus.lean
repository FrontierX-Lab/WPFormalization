import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCuffReferenceLevels
import Papers.WP.Proof.Geometry.SourceBorderedClassics.EquivariantConvexSegment
import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy
import Papers.WP.Proof.Local.ConformalWitness.AnnulusTail.ActualPeripheral
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicGeodesicFamily
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutExteriorPaths
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutData

/-! The chosen original lifted parameter agrees with an actual
reference contour's deck step, up to its orientation and sheet. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.V5.Stage1.BorderedClassics

namespace WP.Spectral.RelativeGeodesic

/-- Use the actual continuous equivariant hyperbolic segment between two
literal lifts of the original parameters with the same endpoint deck. -/
theorem original_freelyHomotopic_of_aligned_deck
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f g : ClosedLoop (OrbitSurface Γ)) (F G : C(unitInterval,ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map) (hG : OrbitSurface.projection Γ ∘ G = g.map)
    (γ : Γ) (hFend : F 1 = (γ : SL(2,ℝ)) • F 0) (hGend : G 1 = (γ : SL(2,ℝ)) • G 0) :
    f.FreelyHomotopic g := by
  let args (p : unitInterval × unitInterval) : (ℍ × ℍ) × unitInterval := ((F p.2, G p.2), p.1)
  have hArgs : Continuous args :=
    ((F.continuous.comp continuous_snd).prodMk (G.continuous.comp continuous_snd)).prodMk
      continuous_fst
  let H : C(unitInterval × unitInterval, ℍ) :=
    ⟨(fun p : (ℍ × ℍ) × unitInterval => physicalSegment p.1.1 p.1.2 p.2) ∘ args,
      continuous_physicalSegment.comp hArgs⟩
  refine ⟨{
    toFun := fun p => OrbitSurface.projection Γ (H p)
    continuous_toFun := (OrbitSurface.continuous_projection Γ).comp H.continuous
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun t => ?_
  }⟩
  · change OrbitSurface.projection Γ (physicalSegment (F t) (G t) 0) = f.map t
    rw [physicalSegment_zero]
    exact congrFun hF t
  · change OrbitSurface.projection Γ (physicalSegment (F t) (G t) 1) = g.map t
    rw [physicalSegment_one]
    exact congrFun hG t
  · change OrbitSurface.projection Γ (physicalSegment (F 0) (G 0) t) =
      OrbitSurface.projection Γ (physicalSegment (F 1) (G 1) t)
    rw [hFend,hGend,physicalSegment_smul]
    exact (OrbitSurface.projection_smul Γ γ _).symm

/-- Deck conjugacy up to inversion provides the original literal free
homotopy. The old lift is unaltered; the genuine reference lift is aligned. -/
theorem original_unorientedFreelyHomotopic_of_deck_conjugacy
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f g : ClosedLoop (OrbitSurface Γ)) (F G : C(unitInterval,ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map) (hG : OrbitSurface.projection Γ ∘ G = g.map)
    (γ δ : Γ) (hFend : F 1 = (γ : SL(2,ℝ)) • F 0) (hGend : G 1 = (δ : SL(2,ℝ)) • G 0)
    (hRel : ∃ d : Γ, δ=d*γ*d⁻¹ ∨ δ=d*γ⁻¹*d⁻¹) : f.UnorientedFreelyHomotopic g := by
  obtain ⟨d,hd | hd⟩ := hRel
  · left
    let G' : C(unitInterval,ℍ) := ⟨fun t => ((d⁻¹ : Γ) : SL(2,ℝ)) • G t,
      (continuous_const_smul ((d⁻¹ : Γ) : SL(2,ℝ))).comp G.continuous⟩
    refine original_freelyHomotopic_of_aligned_deck Γ f g F G' hF ?_ γ hFend ?_
    · funext t
      exact (OrbitSurface.projection_smul Γ d⁻¹ (G t)).trans (congrFun hG t)
    · change ((d⁻¹ : Γ) : SL(2,ℝ)) • G 1 =
        (γ : SL(2,ℝ)) • (((d⁻¹ : Γ) : SL(2,ℝ)) • G 0)
      rw [hGend,hd,Subgroup.coe_mul,Subgroup.coe_mul,mul_smul,mul_smul,
        Subgroup.coe_inv,inv_smul_smul]
  · right
    let G' : C(unitInterval,ℍ) := ⟨fun t => ((d⁻¹ : Γ) : SL(2,ℝ)) • G (unitInterval.symm t),
      (continuous_const_smul ((d⁻¹ : Γ) : SL(2,ℝ))).comp
        (G.continuous.comp unitInterval.continuous_symm)⟩
    refine original_freelyHomotopic_of_aligned_deck Γ f g.reverse F G' hF ?_ γ hFend ?_
    · funext t
      exact (OrbitSurface.projection_smul Γ d⁻¹ (G (unitInterval.symm t))).trans
        (congrFun hG (unitInterval.symm t))
    · change ((d⁻¹ : Γ) : SL(2,ℝ)) • G (unitInterval.symm 1) =
        (γ : SL(2,ℝ)) • (((d⁻¹ : Γ) : SL(2,ℝ)) • G (unitInterval.symm 0))
      rw [unitInterval.symm_one,unitInterval.symm_zero,hGend,hd,Subgroup.coe_mul,
        Subgroup.coe_mul,mul_smul,mul_smul,Subgroup.coe_inv,inv_smul_smul,
        Subgroup.coe_inv,smul_inv_smul]

end WP.Spectral.RelativeGeodesic

/-! A literal original essential contour whose positive representative is
an original cuff has a disjoint simple actual inward cuff level and an
embedded annulus to that level, retaining the original first parameter. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive
open WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

private theorem deck_conjugacy_through_common_origin {G : Type*} [Group G] {a b c : G}
    (hb : ∃ x : G, b=x*a*x⁻¹ ∨ b=x*a⁻¹*x⁻¹)
    (hc : ∃ y : G, c=y*a*y⁻¹ ∨ c=y*a⁻¹*y⁻¹) :
    ∃ d : G, c=d*b*d⁻¹ ∨ c=d*b⁻¹*d⁻¹ := by
  obtain ⟨x,hb | hb⟩ := hb
  · obtain ⟨y,hc | hc⟩ := hc
    · exact ⟨y*x⁻¹,Or.inl (by rw [hb,hc]; group)⟩
    · exact ⟨y*x⁻¹,Or.inr (by rw [hb,hc]; group)⟩
  · obtain ⟨y,hc | hc⟩ := hc
    · exact ⟨y*x⁻¹,Or.inr (by rw [hb,hc]; group)⟩
    · exact ⟨y*x⁻¹,Or.inl (by rw [hb,hc]; group)⟩

/-- The actual simple level in the same open cut avoids the entire given
compact original family and bounds the original-parameter annulus. -/
theorem exists_actual_inward_cuff_reference_annulus
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    let Γ := pieceGroup Δ F z
    let C := pieceDomain Δ F z
    ∀ (p : Classes.Primitive Γ), Classes.trace Γ p ⊆ frontier (imageDomain Γ C) →
      ∀ (f : ClosedLoop (OrbitSurface Γ)), f.Simple →
        (FreeLoops.primitiveLoop Γ (Classes.representative Γ p)).UnorientedFreelyHomotopic f →
        ∀ (K : Set (OrbitSurface Γ)), IsCompact K → K ⊆ interior (imageDomain Γ C) →
          f.trace ⊆ K →
          ∃ (c : Classes.Primitive Δ) (_hc : c ∈ F) (δ : Δ)
              (_hAxis : axisLift Δ c δ ⊆ frontier C) (r : ℝ) (_hr : r ≠ 0)
              (g : ClosedLoop (OrbitSurface Γ)),
            (∀ t : unitInterval, g.map t = OrbitSurface.projection Γ
              ((actualCutLiftFermiChart Δ c δ).symm (r,(t:ℝ)))) ∧ g.Simple ∧
            g.trace ⊆ interior (imageDomain Γ C) ∧ Disjoint K g.trace ∧
            (∃ A : AnnulusBetween f g, range A.map ⊆ interior (imageDomain Γ C)) := by
  let Γ := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  dsimp only
  intro p hp f hf hRep K hCompact hInside hOld
  obtain ⟨c,hc,δ,hAxis,hClass⟩ := exists_original_cuff_lift_of_frontier_primitive Δ F hs hd z hz p hp
  let e := actualCutLiftFermiChart Δ c δ
  let π := OrbitSurface.projection Γ
  let w := Real.arsinh (1 / Real.sinh (Classes.length Δ c / 2))
  have hw : 0 < w := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (by linarith [Classes.length_pos Δ c])))
  have hLevel : ∃ r, r ≠ 0 ∧ |r|<w ∧ ∀ t : ℝ, e.symm (r,t) ∈ cutComponent Δ F z ∧ π (e.symm (r,t)) ∉ K := by
    obtain ⟨ε,hε,hεw,h⟩ := exists_actual_cuff_target_strip_avoiding_compact Δ F hs hd z hz c hc δ hAxis
      K hCompact hInside w hw le_rfl
    rcases h with h | h
    · have hr : ε/2 ∈ Ioo 0 ε := ⟨by linarith,by linarith⟩
      exact ⟨ε/2,hr.1.ne',by rw [abs_of_pos hr.1]; linarith [hr.2],h _ hr⟩
    · have hr : -ε/2 ∈ Ioo (-ε) 0 := ⟨by linarith,by linarith⟩
      exact ⟨-ε/2,hr.2.ne,by rw [abs_of_neg hr.2]; linarith [hr.1],h _ hr⟩
  obtain ⟨r,hr,hrw,hTrack⟩ := hLevel
  obtain ⟨g,hSimple,hg,hgEnd⟩ := exists_simple_actual_cuff_level Δ F hs hd z hz c hc δ hAxis r hrw
  have hGInside : g.trace ⊆ interior (imageDomain Γ C) := by
    rintro x ⟨t,rfl⟩
    rw [hg t]
    change e.symm (r,(t:ℝ)) ∈ π ⁻¹' interior (imageDomain Γ C)
    rw [preimage_interior Γ C (pieceDomain_invariant Δ F z),pieceDomain_interior_eq_component Δ F z hz]
    exact (hTrack (t:ℝ)).1
  have hAvoid : Disjoint K g.trace := by
    apply disjoint_left.mpr
    rintro x hK ⟨t, ht⟩
    have hEq : π (e.symm (r, (t : ℝ))) = x := (hg t).symm.trans ht
    exact (hTrack (t : ℝ)).2 (hEq.symm ▸ hK)
  let u := Classes.representative Γ p
  let v := cutLiftPrimitiveAxis Δ F hs hd z hz c hc δ hAxis
  let γ₀ := (deckEquiv Γ).symm u.deck
  let δ₀ : Γ := ⟨cutLiftGenerator Δ c δ,cutLiftGenerator_mem_pieceGroup Δ F hs hd z hz c hc δ hAxis⟩
  let G : C(unitInterval,ℍ) := ⟨fun t => e.symm (r,(t:ℝ)),
    e.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hG : π ∘ G = g.map := funext fun t => (hg t).symm
  have hGend : G 1 = (δ₀ : SL(2,ℝ)) • G 0 := hgEnd
  have hC : Classes.classOf Γ u = Classes.classOf Γ v := (Classes.class_representative Γ p).trans hClass
  have hv : (deckEquiv Γ).symm v.deck = δ₀ := (deckEquiv Γ).symm_apply_apply δ₀
  have hDeckCuff : ∃ d : Γ, δ₀=d*γ₀*d⁻¹ ∨ δ₀=d*γ₀⁻¹*d⁻¹ := by
    simpa only [hv,γ₀] using conjugateOrInverse_pullback Γ ((Classes.class_eq_iff Γ u v).mp hC)
  obtain ⟨Q,γ,hQ,hEnd⟩ := FreeLoops.exists_deck_lift Γ f
  have hDeckOld := FreeLoops.conjugateOrInverse_of_unorientedFreelyHomotopic Γ
    (FreeLoops.primitiveLoop Γ u) f hRep (primitiveLift Γ u) Q rfl hQ γ₀ γ (primitiveLift_endpoints Γ u) hEnd
  have hClassRef := original_unorientedFreelyHomotopic_of_deck_conjugacy Γ f g Q G hQ hG γ δ₀ hEnd hGend
    (deck_conjugacy_through_common_origin hDeckOld hDeckCuff)
  have hγ₀ : γ₀ ≠ 1 := by
    have he := representedAxis_hyperbolic Γ u γ₀ ((deckEquiv Γ).apply_symm_apply u.deck).symm
    intro h
    rw [h] at he
    norm_num [Matrix.trace_fin_two] at he
  have hγ : γ ≠ 1 := by
    obtain ⟨d,h | h⟩ := hDeckOld
    · rw [h]
      intro h1
      apply hγ₀
      calc γ₀ = d⁻¹ * (d*γ₀*d⁻¹) * d := by group
           _ = 1 := by rw [h1]; group
    · rw [h]
      intro h1
      apply hγ₀
      calc γ₀ = (d⁻¹ * (d*γ₀⁻¹*d⁻¹) * d)⁻¹ := by group
           _ = 1 := by rw [h1]; group
  have hEssential := WP.V5.Local.ConformalWitness.AnnulusTail.nonidentity_endpoint_basedClass_ne_one
    Γ f Q hQ γ hEnd hγ
  have hAnnulus := exists_annulus_between_disjoint_contours_in_cut_interior Δ F z hz
    f g hf hSimple (hOld.trans hInside) hGInside hEssential hClassRef (hAvoid.mono_left hOld)
  exact ⟨c,hc,δ,hAxis,r,hr,g,hg,hSimple,hGInside,hAvoid,hAnnulus⟩

end WP.Spectral.RelativeGeodesic

/-! Use the exact primitive representatives and selected wall set of the
original terminal input to select an interior reference for a cuff curve. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel FiniteCut PrimitiveAxisBridge ConvexDomain FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C

include hs hd hz in
/-- A positive contour omitted from the original selected wall set is
in the actual cuff class. Its true inward annular reference avoids the
entire finite original interface, with its actual parameter and projection. -/
theorem exists_initial_actual_cuff_reference_of_original_selection
    {n : ℕ} (f : Fin n → ClosedLoop X)
    (hCurves : ∀ i, (f i).Simple ∧ smoothClosedLoop Γ C (f i) ∧
      (f i).trace ⊆ relativeInterior Γ C)
    (rep : {i // (closedPieceLoopInOrbit (f i)).PositiveHomotopyLength} → Classes.Primitive Γ)
    (hRep : ∀ i, (FreeLoops.primitiveLoop Γ (Classes.representative Γ (rep i))).UnorientedFreelyHomotopic
      (closedPieceLoopInOrbit (f i)))
    (S : Finset (Classes.Primitive Γ))
    (hS : ∀ c, c ∈ S ↔ (∃ i, rep i=c) ∧ ¬ Classes.trace Γ c ⊆ frontier (imageDomain Γ C)) :
    ∀ i, rep i ∉ S →
      ∃ (c : Classes.Primitive Δ) (_hc : c∈F) (δ : Δ)
        (_hAxis : axisLift Δ c δ ⊆ frontier C) (r : ℝ) (_hr : r≠0)
        (g : ClosedLoop (OrbitSurface Γ)),
        (∀ t : unitInterval, g.map t=OrbitSurface.projection Γ
          ((actualCutLiftFermiChart Δ c δ).symm (r,(t:ℝ)))) ∧
        g.Simple ∧ g.trace ⊆ interior (imageDomain Γ C) ∧
        (∀ j, Disjoint (closedPieceLoopInOrbit (f j)).trace g.trace) ∧
        (∃ A : AnnulusBetween (closedPieceLoopInOrbit (f i)) g,
          range A.map ⊆ interior (imageDomain Γ C)) := by
  intro i hi
  have hOnCuff : Classes.trace Γ (rep i) ⊆ frontier (imageDomain Γ C) := by
    by_contra h
    exact hi ((hS (rep i)).mpr ⟨⟨i,rfl⟩,h⟩)
  let K : Set (OrbitSurface Γ) := ⋃ j : Fin n, (closedPieceLoopInOrbit (f j)).trace
  have hK : IsCompact K := isCompact_iUnion fun j =>
    isCompact_range (closedPieceLoopInOrbit (f j)).map.continuous
  have hInterior : K ⊆ interior (imageDomain Γ C) := by
    rintro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨t,rfl⟩ := hj
    exact (hCurves j).2.2 (mem_range_self t)
  have hSimple : (closedPieceLoopInOrbit (f i)).Simple := by
    intro t ht s hs' he
    exact (hCurves i).1 ht hs' (Subtype.ext he)
  obtain ⟨c,hc,δ,hAxis,r,hr,g,hg,hgs,hgi,hAvoid,hA⟩ := exists_actual_inward_cuff_reference_annulus
    Δ F hs hd z hz (rep i) hOnCuff (closedPieceLoopInOrbit (f i)) hSimple (hRep i) K hK hInterior
    (subset_iUnion (fun j : Fin n => (closedPieceLoopInOrbit (f j)).trace) i.val)
  exact ⟨c,hc,δ,hAxis,r,hr,g,hg,hgs,hgi,
    fun j => hAvoid.mono_left (subset_iUnion (fun k : Fin n => (closedPieceLoopInOrbit (f k)).trace) j),hA⟩

end WP.Spectral.RelativeGeodesic
