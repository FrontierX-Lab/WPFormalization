import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreCheeger
import Papers.WP.Proof.Spectral.Cheeger.DenseGeodesicPerimeter
import Papers.WP.Proof.Geometry.ConnectedCutCarrier.SourceCut
import Papers.WP.Proof.Geometry.ActualCyclicFaceFrontier.ComponentBoundary

/-! The physical connected geodesic cut infimum bounds the BV Cheeger
constant on its identical coherent SL quotient. -/

noncomputable section
set_option autoImplicit false

universe u v w

namespace WP.V5.Stage1.DenseCheeger

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Stage1.ConnectedCut
open WP.V5.CommonBoundary WP.V5.EndpointWaists
open WP.Geometry.HyperbolicModel FiniteCut PrimitiveAxisBridge
open WP.Spectral.DenseCheeger

private theorem orbit_area_pos_of_open
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {D : Set (OrbitSurface Γ)} (hD : IsOpen D) (hne : D.Nonempty) : 0 < OrbitSurface.area Γ D := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ p
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hD _ hp
  obtain ⟨t, ht, hi⟩ := OrbitSurface.exists_ball_projection_isometry Γ z
  let r := min s t
  have hr : 0 < r := lt_min hs ht
  have hinj : Set.InjOn (OrbitSurface.projection Γ) (ball z r) := by
    intro x hx y hy he
    have hm := ball_subset_ball (x := z) (min_le_right s t)
    exact congrArg Subtype.val (hi.injective (a₁ := ⟨x, hm hx⟩) (a₂ := ⟨y, hm hy⟩) he)
  have hArea : OrbitSurface.area Γ (ball (OrbitSurface.projection Γ z) r) =
      volume (ball z r) := by
    rw [← OrbitSurface.image_ball_projection,
      OrbitSurface.area_image Γ isOpen_ball.measurableSet hinj]
  have hmono : OrbitSurface.area Γ (ball (OrbitSurface.projection Γ z) r) ≤
      OrbitSurface.area Γ D :=
    measure_mono ((ball_subset_ball (min_le_left s t)).trans hsub)
  refine lt_of_lt_of_le ?_ hmono
  rw [hArea, WP.Geometry.HyperbolicArea.volume_ball _ _ hr.le]
  exact ENNReal.ofReal_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos)
    (sub_pos.mpr (Real.one_lt_cosh.mpr hr.ne')))

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (hc : ∀ g n X, (A.model g n X).surface.domain = univ)
  {g n : ℕ} (X : G.Moduli g n (fun _ => 0))

local notation "B" => A.model g n X

variable (l : SL2Lift (sourceDeck (A.model g n X).surface))

local instance : DiscreteTopology l.group := source_lift_discrete (A.model g n X).surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free (A.model g n X).surface l
include hc in
private theorem source_cofinite_measure : IsFiniteMeasure (OrbitSurface.area l.group) :=
  ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area (A.model g n X).surface (hc g n X) l)⟩

private theorem physical_region_eq_component {r : ℕ}
    (f : Fin r → H.Primitive g n X) (p : cutComplement A f) :
    physicalComponentRegion A f (ConnectedComponents.mk p) =
      connectedComponentIn (cutComplement A f) p.val := by
  rw [connectedComponentIn_eq_image p.property]
  ext x
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨⟨x, hx⟩, ConnectedComponents.coe_eq_coe'.mp he, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, ConnectedComponents.coe_eq_coe'.mpr hy⟩

private theorem physical_region_disjoint {r : ℕ}
    (f : Fin r → H.Primitive g n X) {K J : ConnectedComponents (cutComplement A f)}
    (h : K ≠ J) : Disjoint (physicalComponentRegion A f K) (physicalComponentRegion A f J) := by
  rw [Set.disjoint_left]
  rintro x ⟨_, hk⟩ ⟨_, hj⟩
  exact h (hk.symm.trans hj)

include hc

/-- Any successful original physical cut bounds the BV Cheeger constant
on the native SL quotient with the very same threshold and side areas. -/
theorem actualBVCheeger_le_of_physical_ratio (a : ℝ) (ha : 0 ≤ a)
    (hcut : X ∈ physicalCommonBoundaryRatioEvent A g n a) :
    letI := source_cofinite_measure A hc X l
    WP.V5.Task2.CriticalMoving.Cheeger.actualBVCheeger l.group ≤ ENNReal.ofReal a := by
  let := source_cofinite_measure A hc X l
  classical
  let E := WP.V5.Stage1.CoherentLift.sourceIsometry (B).surface (hc g n X) l
  let μ := OrbitSurface.area l.group
  let ν := (B).surface.area
  obtain ⟨r, _hr, f, hfinj, hs, _hd, hphysical, hratio⟩ := hcut
  let γ : Fin r ↪ (B).curves.Primitive := ⟨fun i => A.primitiveEquiv g n X (f i),
    (A.primitiveEquiv g n X).injective.comp hfinj⟩
  let F₀ : Finset (B).curves.Primitive := Finset.univ.map γ
  let F := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut (B).surface (hc g n X) (B).curves l F₀
  have hs₀ : ∀ c ∈ F₀, InjOn ((B).surface.project ∘ ((B).curves.representative c).axis)
      (Ico 0 ((B).curves.length c)) := by
    intro c h
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
    exact hs i
  have hsSL := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple (B).surface (hc g n X)
    (B).curves l F₀ hs₀
  have hlen : (∑ c ∈ F, Classes.length l.group c) = ∑ i, H.length (f i) := by
    unfold F WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut F₀
    rw [Finset.sum_map, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    change Classes.length l.group (primitiveEquiv (B).surface (hc g n X) (B).curves l (γ i)) =
      H.length (f i)
    rw [primitiveEquiv_length]
    exact A.length_eq g n X (f i)
  let U := cutComplement A f
  have hU : U = (carrier B F₀)ᶜ := by
    ext p
    constructor
    · rintro hp hcar
      obtain ⟨c, hc', hpc⟩ := mem_iUnion₂.mp hcar
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hc'
      exact hp i hpc
    · intro hp i hpi
      exact hp (mem_iUnion₂.mpr ⟨γ i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩, hpi⟩)
  have hUpre : E ⁻¹' U = (cutTrace l.group F)ᶜ := by
    rw [hU]
    exact source_cut_complement_preimage B (hc g n X) l F₀
  have hUopen : IsOpen U := by
    rw [← (E).toHomeomorph.isOpen_preimage]
    change IsOpen (E ⁻¹' U)
    rw [hUpre]
    exact (MarkedCut.cutTrace_closed l.group F).isOpen_compl
  let : LocallyConnectedSpace (OrbitSurface l.group) :=
    (OrbitSurface.isOpenQuotientMap_projection l.group).isQuotientMap.isCoinducing.locallyConnectedSpace
  let : LocallyConnectedSpace (B).surface.Point := (E).toHomeomorph.symm.locallyConnectedSpace
  let S (K : ConnectedComponents U) := physicalComponentRegion A f K
  have hS (K : ConnectedComponents U) : IsOpen (S K) ∧ (S K).Nonempty ∧ frontier (S K) ⊆ Uᶜ := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe K
    change IsOpen (physicalComponentRegion A f (ConnectedComponents.mk p)) ∧ _
    simp only [S, physical_region_eq_component A X f p]
    refine ⟨hUopen.connectedComponentIn, ⟨p.val, mem_connectedComponentIn p.property⟩, ?_⟩
    exact (WP.V5.Stage1.CyclicFrontier.frontier_component_subset_frontier U p.val).trans
      (by rw [hUopen.frontier_eq]; exact sdiff_subset_compl _ _)
  let : Finite (ConnectedComponents U) := Nat.finite_of_card_ne_zero (by rw [hphysical.1]; decide)
  let FG := Fintype.ofFinite (ConnectedComponents U)
  have hecard : Fintype.card (ConnectedComponents U) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hphysical.1
  let k := (Fintype.equivFinOfCardEq hecard).symm
  have hne : k 0 ≠ k 1 := k.injective.ne (by decide)
  have hsum : ν (S (k 0)) + ν (S (k 1)) ≤ ν univ := by
    rw [← measure_union (physical_region_disjoint A X f hne) (hS (k 1)).1.measurableSet]
    exact measure_mono (subset_univ _)
  have hhalf : ∃ K : ConnectedComponents U, ν (S K) ≤ ν univ / 2 := by
    rcases le_total (ν (S (k 0))) (ν (S (k 1))) with h | h
    · refine ⟨k 0, (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num))
        (Or.inl ENNReal.ofNat_ne_top)).mpr ?_⟩
      rw [mul_comm, two_mul]
      exact (add_le_add le_rfl h).trans hsum
    · refine ⟨k 1, (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num))
        (Or.inl ENNReal.ofNat_ne_top)).mpr ?_⟩
      rw [mul_comm, two_mul]
      exact (add_le_add h le_rfl).trans hsum
  obtain ⟨K, hhalf⟩ := hhalf
  let D := E ⁻¹' S K
  have hD : IsOpen D := (hS K).1.preimage (E).continuous
  have hDne : D.Nonempty := (hS K).2.1.preimage (E).surjective
  have hDcn : Dᶜ.Nonempty := by
    have hneK : ∃ J : ConnectedComponents U, J ≠ K := by
      by_cases hk : k 0 = K
      · exact ⟨k 1, fun hj => hne (hk.trans hj.symm)⟩
      · exact ⟨k 0, hk⟩
    obtain ⟨J, hj⟩ := hneK
    obtain ⟨p, hp⟩ := (hS J).2.1.preimage (E).surjective
    exact ⟨p, fun h => Set.disjoint_left.mp (physical_region_disjoint A X f hj) hp h⟩
  have hfront : frontier D ⊆ cutTrace l.group F := by
    change frontier (E.toHomeomorph ⁻¹' S K) ⊆ cutTrace l.group F
    rw [← (E).toHomeomorph.preimage_frontier]
    change E ⁻¹' frontier (S K) ⊆ cutTrace l.group F
    have h := preimage_mono (f := E) (hS K).2.2
    change E ⁻¹' frontier (S K) ⊆ (E ⁻¹' U)ᶜ at h
    rwa [hUpre, compl_compl] at h
  have hArea : μ D = ν (S K) := (sourceIsometry_area (B).surface (hc g n X) l).measure_preimage
    (hS K).1.measurableSet.nullMeasurableSet
  have hTotal : μ univ = ν univ := by
    have h := (sourceIsometry_area (B).surface (hc g n X) l).measure_preimage
      (s := univ) MeasurableSet.univ.nullMeasurableSet
    rwa [preimage_univ] at h
  have hsmall : μ D ≤ μ univ / 2 := by rwa [hArea, hTotal]
  have hpos := orbit_area_pos_of_open l.group hD hDne
  refine (actualBVcheeger_le_geodesic_cut_ratio l.group F hsSL D hD hDne hDcn hfront hpos hsmall).trans ?_
  apply (ENNReal.div_le_iff_le_mul (Or.inl hpos.ne') (Or.inl (measure_ne_top μ D))).mpr
  rw [hlen, ← ENNReal.ofReal_toReal (measure_ne_top μ D), ← ENNReal.ofReal_mul ha]
  apply ENNReal.ofReal_le_ofReal
  rw [hArea]
  exact hratio K

/-- The exact upper comparison on one original source sample. -/
theorem actualBVCheeger_le_commonBoundaryCheegerInf :
    letI := source_cofinite_measure A hc X l
    WP.V5.Task2.CriticalMoving.Cheeger.actualBVCheeger l.group ≤ commonBoundaryCheegerInf A X := by
  let := source_cofinite_measure A hc X l
  apply le_iInf
  intro a
  exact actualBVCheeger_le_of_physical_ratio A hc X l a.val a.property.1 a.property.2

end WP.V5.Stage1.DenseCheeger
