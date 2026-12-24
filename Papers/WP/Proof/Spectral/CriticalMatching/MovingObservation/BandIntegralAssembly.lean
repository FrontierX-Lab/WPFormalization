import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.ComplexChartIntegrals
import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.PeriodBandImage

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.MovingObservation
open Set MeasureTheory Metric
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.MarkedQuotientTransport WP.V5.Stage1.LocalTrialTransport WP.V5.Stage1.MovingArea
open scoped UpperHalfPlane MatrixGroups

/-- The genuine quotient homeomorphism identifies both directions of the
marked projection fibres. No independent orbit identification is assumed. -/
theorem marking_triangle_fibres (Γ₀ Γ₁ : Subgroup SL(2,ℝ)) (U : Set ℍ) (φ : ℍ → ℍ)
    (e : (OrbitSurface.projection Γ₀ '' U) ≃ₜ (OrbitSurface.projection Γ₁ '' (φ '' U)))
    (he : ∀ z : U,(e (imageProjection (OrbitSurface.projection Γ₀) U z)).val=
      OrbitSurface.projection Γ₁ (φ z.val)) (x y : U) :
    OrbitSurface.projection Γ₀ x.val=OrbitSurface.projection Γ₀ y.val ↔
      OrbitSurface.projection Γ₁ (φ x.val)=OrbitSurface.projection Γ₁ (φ y.val) := by
  constructor
  · intro h
    have hh : imageProjection (OrbitSurface.projection Γ₀) U x=
        imageProjection (OrbitSurface.projection Γ₀) U y := Subtype.ext h
    rw [←he x,←he y,hh]
  · intro h
    have hh : e (imageProjection (OrbitSurface.projection Γ₀) U x)=
        e (imageProjection (OrbitSurface.projection Γ₀) U y) := Subtype.ext (by simpa only [he] using h)
    exact congrArg Subtype.val (e.injective hh)

/-- Actual images of source subsets are the marked projected subsets. -/
theorem marking_triangle_subset_image (Γ₀ Γ₁ : Subgroup SL(2,ℝ))
    (U A : Set ℍ) (hAU : A ⊆ U) (φ : ℍ → ℍ)
    (e : (OrbitSurface.projection Γ₀ '' U) ≃ₜ (OrbitSurface.projection Γ₁ '' (φ '' U)))
    (he : ∀ z : U,(e (imageProjection (OrbitSurface.projection Γ₀) U z)).val=
      OrbitSurface.projection Γ₁ (φ z.val)) :
    Subtype.val '' (e '' ((Subtype.val : (OrbitSurface.projection Γ₀ '' U) → OrbitSurface Γ₀) ⁻¹'
      (OrbitSurface.projection Γ₀ '' A)))=OrbitSurface.projection Γ₁ '' (φ '' A) := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    obtain ⟨z,hz,hzy⟩ := hy
    have hez : imageProjection (OrbitSurface.projection Γ₀) U ⟨z,hAU hz⟩=y := Subtype.ext hzy
    rw [←hez,he]
    exact ⟨φ z,⟨z,hz,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    let y := imageProjection (OrbitSurface.projection Γ₀) U ⟨z,hAU hz⟩
    exact ⟨e y,⟨y,⟨z,hz,rfl⟩,rfl⟩,he ⟨z,hAU hz⟩⟩

/-- A fixed compact observation set has a continuous COMPLEX integral under
actual smooth marking. Global integrability is derived from the genuinely
transported compact raw state, not a finite-total-model-area assumption. -/
theorem marked_compact_observation_integral_continuous
    {J : Set ℝ} (hJ : IsCompact J) (Γ₀ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ₀] [IsCancelSMul Γ₀ ℍ]
    (Γ : J → Subgroup SL(2,ℝ))
    [∀ s,DiscreteTopology (Γ s)] [∀ s,IsCancelSMul (Γ s) ℍ]
    (U : Set ℍ) (hUo : IsOpen U) (φ : ℝ → ℍ → ℍ) (Φ : ℝ × ℂ → ℂ)
    (hΦ : ∀ (s : ℝ) (z : ℍ),Φ (s,(z:ℂ))=(φ s z:ℂ))
    {Ω : Set (ℝ × ℂ)} (hΩ : IsOpen Ω) (hΦsm : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    (hpos : ∀ p∈Ω,0<(Φ p).im) (hJU : ∀ s∈J,∀ z∈U,(s,(z:ℂ))∈Ω)
    (ho : ∀ s : J,_root_.Topology.IsOpenEmbedding (fun z : U => φ s.val z.val))
    (e : ∀ s : J,(OrbitSurface.projection Γ₀ '' U) ≃ₜ
      (OrbitSurface.projection (Γ s) '' (φ s.val '' U)))
    (he : ∀ (s : J) (z : U),(e s (imageProjection (OrbitSurface.projection Γ₀) U z)).val=
      OrbitSurface.projection (Γ s) (φ s.val z.val))
    (u : ActualPDE.Surface Γ₀ → ℂ) (hu : Continuous u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ OrbitSurface.projection Γ₀ '' U)
    (B : Set (ActualPDE.Surface Γ₀)) (hB : IsCompact B)
    (hBU : B ⊆ OrbitSurface.projection Γ₀ '' U) :
    Continuous (fun s : J => ∫ x in
      (Subtype.val '' (e s '' ((Subtype.val : (OrbitSurface.projection Γ₀ '' U) → ActualPDE.Surface Γ₀) ⁻¹' B))),
      transport (e s) (fun y => u y.val) x ∂ActualPDE.surfaceArea (Γ s)) := by
  classical
  let f := fun s : J => transport (e s) (fun y => u y.val)
  have hVo (s : J) : IsOpen (OrbitSurface.projection (Γ s) '' (φ s.val '' U)) := by
    apply (OrbitSurface.isOpenQuotientMap_projection (Γ s)).isOpenMap
    have hh : (fun z : U => φ s.val z.val) '' univ=φ s.val '' U := by aesop
    rw [←hh]
    exact (ho s).isOpenMap _ isOpen_univ
  have hfc (s : J) : Continuous (f s) :=
    transport_continuous (hVo s) (e s) _ (hu.comp continuous_subtype_val) (restrict_compact u hc hs)
  have hfcompact (s : J) : HasCompactSupport (f s) := transport_compact (e s) _ (restrict_compact u hc hs)
  have hfi (s : J) : Integrable (f s) (ActualPDE.surfaceArea (Γ s)) :=
    (hfc s).integrable_of_hasCompactSupport (hfcompact s)
  obtain ⟨m,z,r,hchart,hcover⟩ := actual_compact_injective_charts Γ₀ U hUo B hB hBU
  let A := fun i => liftedPiece Γ₀ B z r i
  have hAK (i : Fin m) : A i ⊆ closedBall (z i) (r i) := liftedPiece_subset_closedBall Γ₀ B z r i
  have hAU (i : Fin m) : A i ⊆ U := (hAK i).trans (hchart i).2.1
  have hAm (i : Fin m) : MeasurableSet (A i) := measurable_liftedPiece Γ₀ B hB.isClosed.measurableSet z r i
  have hpart := projected_liftedPieces_partition Γ₀ B z r hcover
  have hi (s : J) : InjOn (φ s.val) U := by
    intro x hx y hy hxy
    exact congrArg Subtype.val ((ho s).injective (show
      (fun z : U => φ s.val z.val) ⟨x,hx⟩=(fun z : U => φ s.val z.val) ⟨y,hy⟩ from hxy))
  have hqt (s : J) (i : Fin m) : InjOn (OrbitSurface.projection (Γ s)) (φ s.val '' A i) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact congrArg (φ s.val) ((hchart i).2.2 (hAK i hx) (hAK i hy)
      ((marking_triangle_fibres Γ₀ (Γ s) U (φ s.val) (e s) (he s)
        ⟨x,hAU i hx⟩ ⟨y,hAU i hy⟩).mpr hxy))
  have hpieces (i : Fin m) : Continuous (fun s : J =>
      ∫ x in OrbitSurface.projection (Γ s) '' (φ s.val '' A i),f s x ∂ActualPDE.surfaceArea (Γ s)) := by
    exact marked_chart_observation_integral_continuous hJ Γ₀ Γ U
      (isCompact_closedBall (z i) (r i)) (hAm i) (hAK i) (hchart i).2.1 φ Φ hΦ hΩ hΦsm hpos
      (fun s hs z hz => hJU s hs z ((hchart i).2.1 hz)) e he
      (fun s => (hi s).mono (hAU i)) (fun s => hqt s i) u hu (fun s => (hfc s).measurable)
  convert continuous_finsetSum Finset.univ (fun i _ => hpieces i) using 1
  funext s
  have hset : Subtype.val '' (e s '' ((Subtype.val : (OrbitSurface.projection Γ₀ '' U) → ActualPDE.Surface Γ₀) ⁻¹' B))=
      ⋃ i,OrbitSurface.projection (Γ s) '' (φ s.val '' A i) := by
    rw [←hpart.2]
    simp only [preimage_iUnion,image_iUnion]
    congr 1
    funext i
    exact marking_triangle_subset_image Γ₀ (Γ s) U (A i) (hAU i) (φ s.val) (e s) (he s)
  rw [hset]
  apply integral_iUnion_fintype
  · intro i
    have hrestrict : Continuous (fun w : A i => (⟨w.val,hAU i w.property⟩ : U)) :=
      continuous_subtype_val.subtype_mk _
    have hφA : ContinuousOn (φ s.val) (A i) :=
      continuousOn_iff_continuous_domRestrict.mpr ((ho s).continuous.comp hrestrict)
    exact ((hAm i).image_of_continuousOn_injOn hφA ((hi s).mono (hAU i))).image_of_continuousOn_injOn
      (OrbitSurface.continuous_projection _).continuousOn (hqt s i)
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,hxy⟩
    have hexy := (marking_triangle_fibres Γ₀ (Γ s) U (φ s.val) (e s) (he s)
      ⟨x,hAU i hx⟩ ⟨y,hAU j hy⟩).mpr hxy.symm
    exact disjoint_left.mp (hpart.1 hij) ⟨x,hx,rfl⟩ ⟨y,hy,hexy.symm⟩
  · exact fun _ => (hfi s).integrableOn

end WP.V5.Stage1.MovingObservation
