import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.OrbitRadialMetric
import Papers.WP.Proof.Geometry.ActualCuspCutoff.BorelHyperbolicSegment

/-! Once every quotient point has an original graft representative,
the actual quotient geodesic determines the reverse distance inequality. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Brownian.BC.GraftDeterministic
open VertexRoot WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.NativeQuotient

private theorem path_endpoint_dist_le {X : Type*} [MetricSpace X] (γ : ℝ → X)
    (hC : Continuous γ) {L : ℝ}
    (hLocal : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < r →
      dist (γ s) (γ t) ≤ |s - t| * L) :
    dist (γ 1) (γ 0) ≤ L := by
  let S : Set ℝ := Icc 0 1 ∩ {t | dist (γ t) (γ 0) ≤ t*L}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter
      (isClosed_le (hC.dist continuous_const) (continuous_id.mul continuous_const)))
    inter_subset_left
  have h0 : (0 : ℝ) ∈ S := ⟨by norm_num,by simp⟩
  let t := sSup S
  have ht : t ∈ S := hS.sSup_mem ⟨0,h0⟩
  have ht1 : t = 1 := by
    by_contra hne
    have hLt : t < 1 := lt_of_le_of_ne ht.1.2 hne
    obtain ⟨r,hr,hRad⟩ := hLocal t ht.1
    let ε := min (r/2) ((1-t)/2)
    have hε : 0 < ε := lt_min (half_pos hr) (by linarith only [hLt])
    have hεr : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have hεt : ε ≤ (1-t)/2 := min_le_right _ _
    have hE : |t+ε-t| = ε := by rw [add_sub_cancel_left,abs_of_pos hε]
    have hsI : t+ε ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith only [ht.1.1,hε],by linarith only [hLt,hεt]⟩
    have hS' : t+ε ∈ S := by
      refine ⟨hsI,?_⟩
      have hB := hRad (t+ε) hsI (hE.symm ▸ hεr)
      rw [hE] at hB
      exact (dist_triangle _ (γ t) _).trans ((add_le_add hB ht.2).trans_eq (by ring))
    exact (not_lt_of_ge (le_csSup hS.bddAbove hS')) (lt_add_of_pos_right t hε)
  have hEnd : dist (γ t) (γ 0) ≤ t*L := ht.2
  simpa only [ht1,one_mul] using hEnd

private theorem quotient_projection_dist_le (Γ : SurfaceGroup) (z w : ℍ) :
    let := metricSpaceFromSpecification Γ (quotientGeometrySpecification Γ)
    dist (projection Γ z) (projection Γ w) ≤ dist z w := by
  let := metricSpaceFromSpecification Γ (quotientGeometrySpecification Γ)
  change dist (projection Γ z) (projection Γ w) ≤ dist z w
  rw [installed_dist_eq Γ (quotientGeometrySpecification Γ),quotientDistance_projection]
  exact Metric.infDist_le_dist_of_mem (MulAction.mem_orbit_self w)

/-- For the original canonical orbit map, surjectivity implies the whole
distance equality. The upper half plane geodesic joining minimizing deck
representatives is pulled back through the actual open injective map. -/
theorem graftOrbitMap_isometry_of_surjective (g : GraftedData) (G : GraftMetricRegularity g)
    (hS : Function.Surjective (graftOrbitMap g G)) :
    let := metricSpaceFromSpecification (canonicalGraftGroup g)
      (quotientGeometrySpecification (canonicalGraftGroup g))
    Isometry (graftOrbitMap g G) := by
  let Γ := canonicalGraftGroup g
  let M := metricSpaceFromSpecification Γ (quotientGeometrySpecification Γ)
  let : MetricSpace (OrbitSurface Γ) := M
  let f := graftOrbitMap g G
  let e := Equiv.ofBijective f ⟨graftOrbitMap_injective g G,hS⟩
  have heCont : @Continuous (OrbitSurface Γ) (GraftedSurface g G)
      (inferInstance : TopologicalSpace (OrbitSurface Γ)) _
      e.symm := by
    rw [continuous_def]
    intro U hU
    have heq : e.symm ⁻¹' U = f '' U := by
      ext y
      constructor
      · intro hy
        exact ⟨e.symm y,hy,e.apply_symm_apply y⟩
      · rintro ⟨x,hx,rfl⟩
        change e.symm (e x) ∈ U
        rwa [e.symm_apply_apply]
    rw [heq]
    exact isOpenMap_graftOrbitMap g G U hU
  apply Isometry.of_dist_eq
  intro x y
  change dist (f x) (f y) = dist x y
  have hL := (graftOrbitMap_lipschitz g G).dist_le_mul x y
  simp only [NNReal.coe_one,one_mul] at hL
  refine le_antisymm hL ?_
  obtain ⟨z,hz⟩ := projection_surjective Γ (f x)
  obtain ⟨w,hw⟩ := projection_surjective Γ (f y)
  obtain ⟨a,ha⟩ := exists_orbitDistance_eq_dist Γ z w
  let w' := a • w
  have hw' : projection Γ w' = f y := (projection_smul Γ a w).trans hw
  have hDist : dist (f x) (f y) = dist z w' := by
    rw [←hz,←hw,installed_dist_eq Γ (quotientGeometrySpecification Γ),quotientDistance_projection]
    exact ha
  let γ := borelHyperbolicSegment z w'
  obtain ⟨h₀,h₁,hC,hArc,_⟩ := borelHyperbolicSegment_spec z w'
  change γ 0 = z at h₀
  change γ 1 = w' at h₁
  change ∀ s t : ℝ, dist (γ s) (γ t) = |s - t| * dist z w' at hArc
  have hγ : Continuous γ := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hC.continuous
  let η : ℝ → GraftedSurface g G := fun t => e.symm (projection Γ (γ t))
  have hη : Continuous η := heCont.comp ((continuous_projection Γ).comp hγ)
  have hη₀ : η 0 = x := by
    change e.symm (projection Γ (γ 0)) = x
    rw [h₀,hz]
    exact e.symm_apply_apply x
  have hη₁ : η 1 = y := by
    change e.symm (projection Γ (γ 1)) = y
    rw [h₁,hw']
    exact e.symm_apply_apply y
  have hLoc (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ r > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < r → dist (η s) (η t) ≤ |s - t| * dist z w' := by
    obtain ⟨r,hr,hRadius⟩ := graftOrbitMap_local_radial_dist g G (η t)
    have hT : η ⁻¹' ball (η t) r ∈ 𝓝 t :=
      (isOpen_ball.preimage hη).mem_nhds (mem_ball_self hr)
    obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp hT
    refine ⟨d,hd,?_⟩
    intro s _ hs
    have hIn := hBall (show s ∈ ball t d from hs)
    have hEq := hRadius (η s) hIn
    have hf (s : ℝ) : f (η s) = projection Γ (γ s) := e.apply_symm_apply _
    rw [←hEq]
    change dist (f (η s)) (f (η t)) ≤ _
    rw [hf,hf,←hArc]
    exact quotient_projection_dist_le Γ _ _
  have hFinal := path_endpoint_dist_le η hη hLoc
  rw [hη₁,hη₀,←hDist,dist_comm y x] at hFinal
  exact hFinal

/-- The exact original surface is homeomorphic to the image of its
canonical orbit projection, including all original glued sides. -/
def graftOrbitRangeHomeomorph (g : GraftedData) (G : GraftMetricRegularity g) :
    GraftedSurface g G ≃ₜ range (graftOrbitMap g G) := by
  let f := graftOrbitMap g G
  let E := Equiv.ofInjective f (graftOrbitMap_injective g G)
  refine ⟨E,(continuous_graftOrbitMap g G).subtype_mk _,?_⟩
  rw [continuous_def]
  intro U hU
  have he : E.symm ⁻¹' U = Subtype.val ⁻¹' (f '' U) := by
    ext y
    constructor
    · intro hy
      exact ⟨E.symm y,hy,congrArg Subtype.val (E.apply_symm_apply y)⟩
    · rintro ⟨x,hx,he⟩
      have hEq : E x = y := Subtype.ext he
      change E.symm y ∈ U
      rw [←hEq,E.symm_apply_apply]
      exact hx
  change IsOpen (E.symm ⁻¹' U)
  rw [he]
  exact (isOpenMap_graftOrbitMap g G U hU).preimage continuous_subtype_val

private theorem graftOrbitArc_endpoint_le (g : GraftedData) (G : GraftMetricRegularity g)
    (η : ℝ → GraftedSurface g G) (hη : Continuous η) (L : ℝ)
    (hArc :
      let := metricSpaceFromSpecification (canonicalGraftGroup g)
        (quotientGeometrySpecification (canonicalGraftGroup g))
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (graftOrbitMap g G (η s)) (graftOrbitMap g G (η t)) ≤ |s - t| * L) :
    dist (η 1) (η 0) ≤ L := by
  let : MetricSpace (OrbitSurface (canonicalGraftGroup g)) :=
    metricSpaceFromSpecification _ (quotientGeometrySpecification _)
  apply path_endpoint_dist_le η hη
  intro t ht
  obtain ⟨r,hr,hRadius⟩ := graftOrbitMap_local_radial_dist g G (η t)
  have hPre : η ⁻¹' ball (η t) r ∈ 𝓝 t :=
    (isOpen_ball.preimage hη).mem_nhds (mem_ball_self hr)
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp hPre
  refine ⟨d,hd,?_⟩
  intro s hs hNear
  rw [←hRadius _ (hBall (show s ∈ ball t d from hNear))]
  exact hArc s hs t ht

/-- If the original chain metric is proper, no finite point of the actual
orbit quotient can be missed by its canonical orbit map. -/
theorem graftOrbitMap_surjective_of_proper (g : GraftedData) (G : GraftMetricRegularity g)
    (hP : ProperSpace (GraftedSurface g G)) : Function.Surjective (graftOrbitMap g G) := by
  let Γ := canonicalGraftGroup g
  let f := graftOrbitMap g G
  let : T2Space (OrbitSurface Γ) := nativeOrbit_t2 Γ
  let : ProperSpace (GraftedSurface g G) := hP
  let M := metricSpaceFromSpecification Γ (quotientGeometrySpecification Γ)
  let : MetricSpace (OrbitSurface Γ) := M
  let E := graftOrbitRangeHomeomorph g G
  let x := graftedAreaRoot g G
  intro y
  obtain ⟨z,hz⟩ := projection_surjective Γ (f x)
  obtain ⟨w,hw⟩ := projection_surjective Γ y
  let β := borelHyperbolicSegment z w
  obtain ⟨hβ₀,hβ₁,hC,hβDist,_⟩ := borelHyperbolicSegment_spec z w
  change β 0 = z at hβ₀
  change β 1 = w at hβ₁
  change ∀ s t : ℝ, dist (β s) (β t) = |s - t| * dist z w at hβDist
  have hβ : Continuous β := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hC.continuous
  let γ : ℝ → OrbitSurface Γ := projection Γ ∘ β
  have hγ : Continuous γ := (continuous_projection Γ).comp hβ
  have hγ₀ : γ 0 = f x := by change projection Γ (β 0) = f x; rw [hβ₀,hz]
  have hγ₁ : γ 1 = y := by change projection Γ (β 1) = y; rw [hβ₁,hw]
  let T : Set ℝ := {t | t ∈ Icc (0:ℝ) 1 ∧ ∀ s ∈ Icc 0 t, γ s ∈ range f}
  have hT0 : 0 ∈ T := by
    refine ⟨by norm_num,?_⟩
    intro s hs
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rw [hs0,hγ₀]
    exact mem_range_self x
  have hTNonempty : T.Nonempty := ⟨0,hT0⟩
  have hTBound : BddAbove T := ⟨1,fun _ ht => ht.1.2⟩
  let t := sSup T
  have ht0 : 0 ≤ t := le_csSup hTBound hT0
  have ht1 : t ≤ 1 := csSup_le hTNonempty (fun _ ht => ht.1.2)
  let K := f '' closedBall x (dist z w)
  have hK : IsCompact K := (isCompact_closedBall x (dist z w)).image
    (continuous_graftOrbitMap g G)
  have hTk : T ⊆ γ ⁻¹' K := by
    intro τ hτ
    let c (s : ℝ) := min (max s 0) 1
    let d (s : ℝ) := τ*c s
    have hc : Continuous c := (continuous_id.max continuous_const).min continuous_const
    have hd : Continuous d := continuous_const.mul hc
    have hcIn (s : ℝ) : c s ∈ Icc (0:ℝ) 1 :=
      ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩
    have hdIn (s : ℝ) : d s ∈ Icc (0:ℝ) τ := by
      rcases hcIn s with ⟨hs0,hs1⟩
      exact ⟨mul_nonneg hτ.1.1 hs0,by simpa using mul_le_mul_of_nonneg_left hs1 hτ.1.1⟩
    let lift (s : ℝ) : range f := ⟨γ (d s),hτ.2 _ (hdIn s)⟩
    let η : ℝ → GraftedSurface g G := fun s => E.symm (lift s)
    have hfη (s : ℝ) : f (η s) = γ (d s) := by
      have hh := congrArg Subtype.val (E.apply_symm_apply (lift s))
      change f (η s) = γ (d s) at hh
      exact hh
    have hη : Continuous η := E.symm.continuous.comp ((hγ.comp hd).subtype_mk _)
    have hcEq (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : d s = τ*s := by
      simp only [d,c,max_eq_left hs.1,min_eq_left hs.2]
    have hArc (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1)
        (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
        dist (f (η s)) (f (η u)) ≤ |s - u| * (τ*dist z w) := by
      rw [hfη,hfη,hcEq s hs,hcEq u hu]
      change dist (projection Γ (β (τ*s))) (projection Γ (β (τ*u))) ≤ _
      have hh := (quotient_projection_dist_le Γ (β (τ*s)) (β (τ*u))).trans_eq (hβDist _ _)
      rw [←mul_sub,abs_mul,abs_of_nonneg hτ.1.1] at hh
      exact hh.trans_eq (by ring)
    have hη₀ : η 0 = x := by
      apply graftOrbitMap_injective g G
      change f (η 0) = f x
      rw [hfη,hcEq 0 ⟨by norm_num,by norm_num⟩,mul_zero,hγ₀]
    have hη₁ : f (η 1) = γ τ := by
      rw [hfη,hcEq 1 ⟨by norm_num,by norm_num⟩,mul_one]
    refine ⟨η 1,?_ ,hη₁⟩
    have hD := graftOrbitArc_endpoint_le g G η hη (τ*dist z w) hArc
    rw [hη₀] at hD
    exact hD.trans (by
      simpa using mul_le_mul_of_nonneg_right hτ.1.2 (dist_nonneg (x := z) (y := w)))
  have hAtSupK : t ∈ γ ⁻¹' K :=
    (closure_minimal hTk (hK.isClosed.preimage hγ)) (csSup_mem_closure hTNonempty hTBound)
  have hAtSup : γ t ∈ range f := by
    obtain ⟨q,_,hq⟩ := hAtSupK
    exact ⟨q,hq⟩
  have hAllBefore (s : ℝ) (hs : s ∈ Icc 0 t) : γ s ∈ range f := by
    rcases lt_or_eq_of_le hs.2 with hsLt | rfl
    · obtain ⟨u,hu,hsu⟩ := exists_lt_of_lt_csSup hTNonempty hsLt
      exact hu.2 s ⟨hs.1,hsu.le⟩
    · exact hAtSup
  have htEq : t = 1 := by
    by_contra hne
    have hLt : t < 1 := lt_of_le_of_ne ht1 hne
    have hN : γ ⁻¹' range f ∈ 𝓝 t :=
      ((isOpen_range_graftOrbitMap g G).preimage hγ).mem_nhds hAtSup
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hN
    let ε := min (r/2) ((1-t)/2)
    have hε : 0 < ε := lt_min (half_pos hr) (by linarith only [hLt])
    have hεr : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have hεt : ε ≤ (1-t)/2 := min_le_right _ _
    have hNext : t+ε ∈ T := by
      refine ⟨⟨by linarith only [ht0,hε],by linarith only [hLt,hεt]⟩,?_⟩
      intro s hs
      by_cases h : s ≤ t
      · exact hAllBefore s ⟨hs.1,h⟩
      · apply hBall
        rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
        linarith only [hs.2,hεr]
    exact (not_lt_of_ge (le_csSup hTBound hNext)) (lt_add_of_pos_right t hε)
  rw [htEq,hγ₁] at hAtSup
  exact hAtSup

end WP.V5.Brownian.BC.GraftDeterministic
