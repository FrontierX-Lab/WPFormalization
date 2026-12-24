import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.ClassicalRealization
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.Local.T0.PSLActionGeometry

/-! The deck translates of the literal glued triangles cover the actual
upper half plane. The quotient area is precisely their original area sum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving.Joint

/-- Every point of the original cover belongs to an actual deck translate
of an atlas triangle from the same glued quotient. -/
theorem actual_finite_atlas_cover (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (z : ℍ) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    ∃ (v : Vertex (.inl t.val)) (q : Triangle) (a : Deck Γ),
      z = (a:PSL2) • (R.geometry.atlas.chart v • q.val) := by
  intro Γ
  let T := R.geometry.regular.metric
  let : MetricSpace (OrbitSurface Γ) := metricSpaceFromSpecification Γ R.geometry.orbitGeometry
  obtain ⟨o,ho⟩ := R.geometry.isometry.surjective (projection Γ z)
  let _ : PseudoMetricSpace (RawPoint (.inl t.val)) := chainPremetric (.inl t.val) T
  obtain ⟨⟨v,q⟩,hq⟩ := SeparationQuotient.surjective_mk o
  have he : pieceMap (.inl t.val) T v q = o := hq
  rw [←he,R.geometry.onPieces] at ho
  obtain ⟨a,ha⟩ := (projection_eq_iff Γ _ _).mp ho
  exact ⟨v,q,a,ha.symm⟩

/-- The quotient area is the sum of the pushforward areas of the exact
finite atlas tiles, using the original geometric realization. -/
theorem actual_finite_atlas_quotient_area (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    area Γ = Measure.sum (fun v : Vertex (.inl t.val) => triangleArea.map
      (fun q : Triangle => projection Γ (R.geometry.atlas.chart v • q.val))) := by
  intro Γ
  have h := R.geometry.area_preserving.map_eq
  rw [gluedArea,Measure.map_sum R.geometry.area_preserving.measurable.aemeasurable] at h
  rw [←h]
  congr 1
  funext v
  rw [Measure.map_map R.geometry.area_preserving.measurable
    (R.geometry.regular.pieces_continuous v).measurable]
  congr 1
  funext q
  exact R.geometry.onPieces v q

private theorem actual_finite_atlas_open_lift_area (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (U : Set ℍ) (hU : IsOpen U)
    (hInj : InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection R.cusps.lift.group) U) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    area Γ (projection Γ '' U) = volume U := by
  intro Γ
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let q := WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
  let f := liftForward Γ R.cusps.lift
  have hM := liftForward_measurePreserving Γ R.cusps.lift R.geometry.orbitGeometry
  have hO : IsOpen (projection Γ '' U) := (isOpenQuotientMap_projection Γ).isOpenMap _ hU
  rw [←hM.map_eq,Measure.map_apply hM.measurable hO.measurableSet]
  have hEq : f ⁻¹' (projection Γ '' U) = q '' U := by
    ext v
    change (f v ∈ projection Γ '' U) ↔ v ∈ q '' U
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,(liftForward_bijective Γ R.cusps.lift).injective he⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
  change WP.Geometry.HyperbolicModel.OrbitSurface.area Δ (f ⁻¹' (projection Γ '' U)) = _
  rw [hEq]
  exact WP.Geometry.HyperbolicModel.OrbitSurface.area_image Δ hU.measurableSet hInj

/-- The literal developed interiors are disjoint for distinct actual
tile and deck addresses. An overlapping open patch would give two
copies of positive hyperbolic area in the same quotient-area sum. -/
theorem actual_finite_atlas_interiors_disjoint (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    Pairwise fun a b : Vertex (.inl t.val) × Deck Γ =>
      Disjoint ((fun x : ℍ => (a.2:PSL2) • (R.geometry.atlas.chart a.1 • x)) '' interior triangleRegion)
        ((fun x : ℍ => (b.2:PSL2) • (R.geometry.atlas.chart b.1 • x)) '' interior triangleRegion) := by
  classical
  intro Γ A B hAB
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  apply disjoint_left.mpr
  rintro z ⟨x,hx,hX⟩ ⟨y,hy,hY⟩
  let E : ℍ ≃ₜ ℍ := Homeomorph.smul ((A.2:PSL2)*R.geometry.atlas.chart A.1)
  let F : ℍ ≃ₜ ℍ := Homeomorph.smul ((B.2:PSL2)*R.geometry.atlas.chart B.1)
  have hE : E x = z := by
    change ((A.2:PSL2)*R.geometry.atlas.chart A.1) • x = z
    rwa [mul_smul]
  have hF : F y = z := by
    change ((B.2:PSL2)*R.geometry.atlas.chart B.1) • y = z
    rwa [mul_smul]
  have hXY : A.1 ≠ B.1 ∨ x ≠ y := by
    by_contra! h
    have hAct : (A.2:PSL2) • (R.geometry.atlas.chart A.1 • x) =
        (B.2:PSL2) • (R.geometry.atlas.chart A.1 • x) := by
      rw [←h.1,←h.2] at hY
      exact hX.trans hY.symm
    let a := R.cusps.lift.equivalence.symm A.2
    let b := R.cusps.lift.equivalence.symm B.2
    have hLift : a • (R.geometry.atlas.chart A.1 • x) = b • (R.geometry.atlas.chart A.1 • x) := by
      change (a:SL(2,ℝ)) • (R.geometry.atlas.chart A.1 • x) =
        (b:SL(2,ℝ)) • (R.geometry.atlas.chart A.1 • x)
      rw [←lift_action Γ R.cusps.lift a,←lift_action Γ R.cusps.lift b]
      have hA : R.cusps.lift.equivalence a = A.2 := R.cusps.lift.equivalence.apply_symm_apply _
      have hB : R.cusps.lift.equivalence b = B.2 := R.cusps.lift.equivalence.apply_symm_apply _
      rw [hA,hB]
      exact hAct
    have he := IsCancelSMul.right_cancel a b (R.geometry.atlas.chart A.1 • x) hLift
    have hab : A.2 = B.2 := by
      have hEq := congrArg (fun p : Δ => R.cusps.lift.equivalence p) he
      simpa only [a,b,MulEquiv.apply_symm_apply] using hEq
    exact hAB (Prod.ext h.1 hab)
  obtain ⟨S,T,hS,hT,hxS,hyT,hST⟩ : ∃ S T : Set ℍ,
      IsOpen S ∧ IsOpen T ∧ x ∈ S ∧ y ∈ T ∧ (A.1 ≠ B.1 ∨ Disjoint S T) := by
    rcases hXY with h | h
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,mem_univ _,mem_univ _,.inl h⟩
    · obtain ⟨S,T,hS,hT,hxS,hyT,hD⟩ := t2_separation h
      exact ⟨S,T,hS,hT,hxS,hyT,.inr hD⟩
  obtain ⟨r,hr,hBi⟩ :=
    WP.Geometry.HyperbolicModel.OrbitSurface.exists_ball_projection_isometry Δ z
  let U := (E '' (S ∩ interior triangleRegion)) ∩
    (F '' (T ∩ interior triangleRegion)) ∩ ball z r
  have hU : IsOpen U := ((E.isOpenMap _ (hS.inter isOpen_interior)).inter
    (F.isOpenMap _ (hT.inter isOpen_interior))).inter isOpen_ball
  have hz : z ∈ U :=
    ⟨⟨⟨x,⟨hxS,hx⟩,hE⟩,⟨y,⟨hyT,hy⟩,hF⟩⟩,mem_ball_self hr⟩
  have hinj : InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ) U := by
    intro s hs u hu he
    exact congrArg Subtype.val (hBi.injective (a₁ := ⟨s,hs.2⟩) (a₂ := ⟨u,hu.2⟩) he)
  let V := projection Γ '' U
  have hV : MeasurableSet V := ((isOpenQuotientMap_projection Γ).isOpenMap _ hU).measurableSet
  have hVol := actual_finite_atlas_open_lift_area t R U hU hinj
  change area Γ V = volume U at hVol
  have hPos : 0 < volume U := hU.measure_pos volume ⟨z,hz⟩
  have hSmall : U ⊆ closedBall z r := fun _ h => ball_subset_closedBall h.2
  have hFin : volume U < ⊤ := (measure_mono hSmall).trans_lt
    ((isCompact_closedBall z r).measure_lt_top (μ := volume))
  let sheet (a : Vertex (.inl t.val) × Deck Γ) : Set Triangle :=
    Subtype.val ⁻¹' (fun x : ℍ => ((a.2:PSL2)*R.geometry.atlas.chart a.1) • x) ⁻¹' U
  have hsMeas (a : Vertex (.inl t.val) × Deck Γ) : MeasurableSet (sheet a) :=
    (hU.measurableSet.preimage (continuous_const_smul _).measurable).preimage measurable_subtype_coe
  have hPush (a : Vertex (.inl t.val) × Deck Γ) :
      sheet a ⊆ (fun x : Triangle => projection Γ (R.geometry.atlas.chart a.1 • x.val)) ⁻¹' V := by
    intro x hx
    change ((a.2:PSL2)*R.geometry.atlas.chart a.1) • x.val ∈ U at hx
    refine ⟨_,hx,?_⟩
    rw [mul_smul]
    exact projection_smul Γ a.2 _
  have hMass (a : Vertex (.inl t.val) × Deck Γ)
      (ha : U ⊆ (fun x : ℍ => ((a.2:PSL2)*R.geometry.atlas.chart a.1) • x) '' interior triangleRegion) :
      triangleArea (sheet a) = volume U := by
    rw [triangleArea,comap_subtype_coe_apply triangleRegion_measurable]
    have hEq : Subtype.val '' sheet a =
        (fun x : ℍ => ((a.2:PSL2)*R.geometry.atlas.chart a.1) • x) ⁻¹' U := by
      ext x
      refine ⟨?_,?_⟩
      · rintro ⟨q,hq,rfl⟩
        exact hq
      · intro hx
        obtain ⟨q,hq,he⟩ := ha hx
        have hEq := MulAction.injective ((a.2:PSL2)*R.geometry.atlas.chart a.1) he
        exact ⟨⟨x,interior_subset (hEq ▸ hq)⟩,hx,rfl⟩
    rw [hEq]
    exact (WP.V5.RootedHolonomy.measurePreserving_psl _).measure_preimage hU.measurableSet.nullMeasurableSet
  have hAarea := hMass A (fun s hs => by
    obtain ⟨q,hq,he⟩ := hs.1.1
    exact ⟨q,hq.2,he⟩)
  have hBarea := hMass B (fun s hs => by
    obtain ⟨q,hq,he⟩ := hs.1.2
    exact ⟨q,hq.2,he⟩)
  let m (u : Vertex (.inl t.val)) : Measure (OrbitSurface Γ) :=
    triangleArea.map (fun x : Triangle => projection Γ (R.geometry.atlas.chart u • x.val))
  have hEval (u : Vertex (.inl t.val)) : m u V =
      triangleArea ((fun x : Triangle => projection Γ (R.geometry.atlas.chart u • x.val)) ⁻¹' V) :=
    Measure.map_apply ((measurable_projection Γ).comp
      ((continuous_const_smul _).comp continuous_subtype_val).measurable) hV
  have hQuote := actual_finite_atlas_quotient_area t R
  change area Γ = Measure.sum m at hQuote
  have hLe (u : Vertex (.inl t.val)) : m u V ≤ area Γ V := by
    rw [hQuote,Measure.sum_apply _ hV]
    exact ENNReal.le_tsum (f := fun v => m v V) u
  have hBig : volume U + volume U ≤ area Γ V := by
    by_cases h : A.1 ≠ B.1
    · rw [hQuote,Measure.sum_apply _ hV]
      have hh := ENNReal.sum_le_tsum ({A.1,B.1} : Finset (Vertex (.inl t.val)))
        (f := fun v => m v V)
      rw [Finset.sum_pair h] at hh
      have hA : volume U ≤ m A.1 V := by rw [←hAarea,hEval]; exact measure_mono (hPush A)
      have hB : volume U ≤ m B.1 V := by rw [←hBarea,hEval]; exact measure_mono (hPush B)
      exact (add_le_add hA hB).trans hh
    · have he : A.1 = B.1 := not_ne_iff.mp h
      have hST' : Disjoint S T := hST.resolve_left h
      have hD : Disjoint (sheet A) (sheet B) := by
        apply disjoint_left.mpr
        intro s h1 h2
        have hp1 : E s.val ∈ U := h1
        have hp2 : F s.val ∈ U := h2
        obtain ⟨u,hu,hue⟩ := hp1.1.1
        obtain ⟨v,hv,hve⟩ := hp2.1.2
        exact (disjoint_left.mp hST') (E.injective hue ▸ hu.1) (F.injective hve ▸ hv.1)
      have hShare : sheet A ∪ sheet B ⊆
          (fun x : Triangle => projection Γ (R.geometry.atlas.chart A.1 • x.val)) ⁻¹' V := by
        apply union_subset (hPush A)
        rw [he]
        exact hPush B
      have hMi := measure_mono (μ := triangleArea) hShare
      rw [measure_union hD (hsMeas B),hAarea,hBarea,←hEval] at hMi
      exact hMi.trans (hLe A.1)
  rw [hVol] at hBig
  have hReal := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hFin.ne,hFin.ne⟩) hFin.ne).mpr hBig
  rw [ENNReal.toReal_add hFin.ne hFin.ne] at hReal
  linarith only [hReal,ENNReal.toReal_pos hPos.ne' hFin.ne]

end WP.V5.Brownian.BC
