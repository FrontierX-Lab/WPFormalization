import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Dirichlet

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
namespace WP.V5.Stage1.NativeQuotient
open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation

/-- The existing Dirichlet domain is an exact fundamental domain of the
actual PSL action. -/
theorem native_dirichletDomain_isFundamental (Γ : SurfaceGroup) :
    IsFundamentalDomain (Deck Γ) (dirichletDomain Γ) (volume : Measure ℍ) := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let := WP.V5.Stage1.CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  refine IsFundamentalDomain.mk' (measurable_dirichletDomain Γ).nullMeasurableSet ?_
  intro z
  obtain ⟨w, hw, he⟩ := exists_mem_nativeDirichletDomain Γ z
  obtain ⟨a, ha⟩ := (projection_eq_iff Γ z w).mp he.symm
  have haMem : a • z ∈ dirichletDomain Γ := by rwa [ha]
  refine ⟨a, haMem, ?_⟩
  intro b hb
  apply IsCancelSMul.right_cancel b a z
  apply dirichletDomain_injOn Γ hb haMem
  rw [projection_smul, projection_smul]

private theorem preimage_image_projection (Γ : SurfaceGroup) (s : Set ℍ) :
    projection Γ ⁻¹' (projection Γ '' s) = ⋃ a : Deck Γ, a • s := by
  ext z
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨a, ha⟩ := (projection_eq_iff Γ w z).mp he
    exact Set.mem_iUnion.mpr ⟨a, ⟨w, hw, ha⟩⟩
  · intro hz
    obtain ⟨a, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
    exact ⟨w, hw, (projection_smul Γ a w).symm⟩

private theorem pairwise_disjoint_translates (Γ : SurfaceGroup) {s : Set ℍ}
    (hinj : Set.InjOn (projection Γ) s) :
    Pairwise (fun a b : Deck Γ => Disjoint (a • s) (b • s)) := by
  let := WP.V5.Stage1.CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, hax⟩ ⟨y, hy, hby⟩
  have hxy : x = y := hinj hx hy (by
    calc
      projection Γ x = projection Γ z := by rw [← hax, projection_smul]
      _ = projection Γ y := by rw [← hby, projection_smul])
  subst y
  exact hab (IsCancelSMul.right_cancel a b x (hax.trans hby.symm))

/-- Original Dirichlet pushforward preserves the hyperbolic area of every
injective Borel piece of the actual PSL cover. -/
theorem native_area_image (Γ : SurfaceGroup) {s : Set ℍ} (hs : MeasurableSet s)
    (hinj : Set.InjOn (projection Γ) s) : area Γ (projection Γ '' s) = volume s := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let : T2Space (OrbitSurface Γ) := nativeOrbit_t2 Γ
  let : SMulInvariantMeasure (Deck Γ) ℍ volume :=
    ⟨fun a _ h => (WP.V5.RootedHolonomy.measurePreserving_psl (a : PSL2)).measure_preimage
      h.nullMeasurableSet⟩
  have himage : MeasurableSet (projection Γ '' s) :=
    hs.image_of_continuousOn_injOn (continuous_projection Γ).continuousOn hinj
  rw [area, Measure.map_apply (measurable_projection Γ) himage,
    Measure.restrict_apply (measurable_projection Γ himage), preimage_image_projection,
    Set.iUnion_inter, measure_iUnion₀]
  · exact ((native_dirichletDomain_isFundamental Γ).measure_eq_tsum s).symm
  · intro a b hab
    exact ((pairwise_disjoint_translates Γ hinj hab).mono
      Set.inter_subset_left Set.inter_subset_left).aedisjoint
  · intro a
    exact (hs.nullMeasurableSet.smul a).inter (measurable_dirichletDomain Γ).nullMeasurableSet

/-- The original area is locally finite on every actual quotient, including
quotients of infinite total area. -/
theorem native_area_locallyFinite (Γ : SurfaceGroup) : IsLocallyFiniteMeasure (area Γ) := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let := WP.V5.Stage1.CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  constructor
  intro x
  obtain ⟨z, rfl⟩ := projection_surjective Γ x
  obtain ⟨U, hU, hsep⟩ :=
    ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self (Deck Γ) z
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hinj : Set.InjOn (projection Γ) (Metric.ball z r) := by
    intro u hu v hv he
    obtain ⟨a, ha⟩ := (projection_eq_iff Γ u v).mp he
    have hf : a • z = z := hsep a ⟨v, ⟨u, hball hu, ha⟩, hball hv⟩
    rwa [IsCancelSMul.eq_one_of_smul hf, one_smul] at ha
  have hopen : IsOpen (projection Γ '' Metric.ball z r) :=
    (isOpenQuotientMap_projection Γ).isOpenMap _ Metric.isOpen_ball
  refine ⟨_, hopen.mem_nhds ⟨z, Metric.mem_ball_self hr, rfl⟩, ?_⟩
  rw [native_area_image Γ Metric.isOpen_ball.measurableSet hinj]
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt
    (isCompact_closedBall z r).measure_lt_top

/-- The literal native Dirichlet area is the pushforward of the ordinary
hyperbolic quotient area for exactly the same coherent action. -/
theorem liftForward_measurePreserving (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    let := WP.V5.Stage1.CoherentLift.lift_discrete (Deck Γ) l
    let := WP.V5.Stage1.CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    let := WP.V5.Stage1.CoherentLift.lift_free (Deck Γ) l
    MeasurePreserving (WP.V5.Task2.CriticalMoving.Joint.liftForward Γ l)
      (WP.Geometry.HyperbolicModel.OrbitSurface.area l.group) (area Γ) := by
  dsimp only
  let := WP.V5.Stage1.CoherentLift.lift_discrete (Deck Γ) l
  let := WP.V5.Stage1.CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := WP.V5.Stage1.CoherentLift.lift_free (Deck Γ) l
  refine ⟨WP.V5.Task2.CriticalMoving.Joint.liftForward_measurable Γ l, ?_⟩
  rw [WP.Geometry.HyperbolicModel.OrbitSurface.area_eq_map_restrict l.group
    (dirichletDomain_isFundamental Γ l)]
  rw [Measure.map_map (WP.V5.Task2.CriticalMoving.Joint.liftForward_measurable Γ l)
    (WP.Geometry.HyperbolicModel.OrbitSurface.measurable_projection l.group)]
  rfl

theorem area_image (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    {s : Set ℍ} (hs : MeasurableSet s) (hinj : Set.InjOn (projection Γ) s) :
    area Γ (projection Γ '' s) = volume s := by
  let := WP.V5.Stage1.CoherentLift.lift_discrete (Deck Γ) l
  let := WP.V5.Stage1.CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := WP.V5.Stage1.CoherentLift.lift_free (Deck Γ) l
  let : T2Space (OrbitSurface Γ) :=
    (WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Γ l).symm.isEmbedding.t2Space
  have hinjSL : Set.InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group) s := by
    intro z hz w hw he
    exact hinj hz hw (congrArg (WP.V5.Task2.CriticalMoving.Joint.liftForward Γ l) he)
  have himage : MeasurableSet (projection Γ '' s) :=
    hs.image_of_continuousOn_injOn (continuous_projection Γ).continuousOn hinj
  have hpre : WP.V5.Task2.CriticalMoving.Joint.liftForward Γ l ⁻¹' (projection Γ '' s) =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group '' s := by
    ext x
    constructor
    · rintro ⟨z, hz, he⟩
      refine ⟨z, hz, ?_⟩
      apply (WP.V5.Task2.CriticalMoving.Joint.liftForward_bijective Γ l).1
      exact he
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
  have hm := (liftForward_measurePreserving Γ l).measure_preimage himage.nullMeasurableSet
  rw [hpre, WP.Geometry.HyperbolicModel.OrbitSurface.area_image l.group hs hinjSL] at hm
  exact hm.symm

/-- Local finiteness is transported through the SAME quotient homeomorphism
and proved physical area equality, without a finite-total-area premise. -/
theorem area_locallyFinite (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsLocallyFiniteMeasure (area Γ) := by
  let := WP.V5.Stage1.CoherentLift.lift_discrete (Deck Γ) l
  let := WP.V5.Stage1.CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := WP.V5.Stage1.CoherentLift.lift_free (Deck Γ) l
  let E := WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Γ l
  have hMP : MeasurePreserving E (WP.Geometry.HyperbolicModel.OrbitSurface.area l.group)
      (area Γ) := liftForward_measurePreserving Γ l
  constructor
  intro x
  obtain ⟨u, rfl⟩ := E.surjective x
  obtain ⟨s, hu, hs, hfinite⟩ :=
    (WP.Geometry.HyperbolicModel.OrbitSurface.area l.group).exists_isOpen_measure_lt_top u
  have hopen := E.isOpenMap s hs
  refine ⟨E '' s, hopen.mem_nhds ⟨u, hu, rfl⟩, ?_⟩
  have he := hMP.measure_preimage hopen.measurableSet.nullMeasurableSet
  rw [Set.preimage_image_eq s E.injective] at he
  rw [← he]
  exact hfinite

end WP.V5.Stage1.NativeQuotient
