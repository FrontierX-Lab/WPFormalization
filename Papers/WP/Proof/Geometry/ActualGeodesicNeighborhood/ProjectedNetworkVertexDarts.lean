import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ProjectedNetworkEndpointGerms

/-! The two local rails incident at a marked vertex agree exactly with
the original directed parametrizations. The original successor identifies
their common radial seam. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable {N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)} {R : NetworkRotation N}
variable {angle : ∀ p : OrbitSurface Γ, DartAt N p → ℝ}
variable {C : ActualNetworkVertexRails N R angle} (G : ActualNetworkEdgeRails C)
variable (ε : ℝ) (hε : 0 < ε)
variable (hWidth : ∀ (d : NetworkDart N) (s : I) (r : ℝ), |r| < ε →
  ‖originalLiftedDartRail G d (s.val,r)‖ < 1)

/-- Actual nonnegative longitude of an original outgoing dart in the
chosen single Klein chart, measured from its written vertex. -/
def originalVertexDartLongitude (p : OrbitSurface Γ) (hp : p ∈ N.vertices)
    (d : DartAt N p) (s : I) : ℝ :=
  let K := C p hp
  let i := K.dart.symm d
  kleinRayCoordinate (klein K.center) (angle p d)
    (klein (K.lift i ((N.finish d.val.1-N.start d.val.1)*s.val)))

/-- The affine dart parameter starts at the true original ray origin. -/
theorem originalVertexDartLongitude_zero (p : OrbitSurface Γ) (hp : p ∈ N.vertices)
    (d : DartAt N p) :
    originalVertexDartLongitude (C := C) p hp d 0 = 0 := by
  unfold originalVertexDartLongitude
  simp [kleinRayCoordinate,(C p hp).lift_zero]

/-- The two incident directions retain the literal zero longitude of
the original vertex, and every positive parameter has positive longitude. -/
theorem originalVertexDartLongitude_nonneg (p : OrbitSurface Γ) (hp : p ∈ N.vertices)
    (d : DartAt N p) (s : I) :
    0 ≤ originalVertexDartLongitude (C := C) p hp d s ∧
      (0 < originalVertexDartLongitude (C := C) p hp d s ↔ 0 < s.val) := by
  let K := C p hp
  let i := K.dart.symm d
  have hL := sub_pos.mpr (N.interval_pos d.val.1)
  have h := K.extended_ray i ((N.finish d.val.1-N.start d.val.1)*s.val) (mul_nonneg hL.le s.property.1)
  have he : K.dart i = d := K.dart.apply_symm_apply d
  rw [he] at h
  exact ⟨h.1,h.2.1.trans (mul_pos_iff_of_pos_left hL)⟩

/-- One outgoing chart's exact physical longitude separates the
original unit-interval parameters of that dart. -/
theorem originalVertexDartLongitude_injective (p : OrbitSurface Γ) (hp : p ∈ N.vertices)
    (d : DartAt N p) :
    Injective (originalVertexDartLongitude (C := C) p hp d) := by
  let K := C p hp
  let i := K.dart.symm d
  let L := N.finish d.val.1-N.start d.val.1
  have hL : 0 < L := sub_pos.mpr (N.interval_pos d.val.1)
  have he : K.dart i = d := K.dart.apply_symm_apply d
  intro s t h
  unfold originalVertexDartLongitude at h
  have h' := K.injectiveOn_extended_ray_coordinate i
    (show L*s.val ∈ Ici (0 : ℝ) from mul_nonneg hL.le s.property.1)
    (show L*t.val ∈ Ici (0 : ℝ) from mul_nonneg hL.le t.property.1)
    (by simpa only [he] using h)
  exact Subtype.ext (mul_left_cancel₀ hL.ne' h')

theorem originalVertexDartLongitude_continuous (p : OrbitSurface Γ) (hp : p ∈ N.vertices)
    (d : DartAt N p) : Continuous (originalVertexDartLongitude (C := C) p hp d) :=
  (kleinRayCoordinate_contDiff _ _).continuous.comp
    (continuous_klein.comp (((C p hp).lift_isometry _).continuous.comp
      (continuous_const.mul continuous_subtype_val)))

/-- At a literal original start point the projected strip is the right
side of its actual outgoing vertex ray. -/
theorem projectedNetworkDartRail_start_at_vertex (p : OrbitSurface Γ) (hp : p ∈ N.vertices)
    (d : DartAt N p) :
    let K := C p hp
    let i := K.dart.symm d
    ∀ᶠ q : I × I in 𝓝 ((0 : I),(0 : I)),
      let z := K.railPoint i false (originalVertexDartLongitude (C := C) p hp d q.1)
        (ε/2*q.2.val)
      z ∈ K.chart.target ∧ projectedNetworkDartRail G ε hε hWidth d.val q = K.chart.symm z := by
  obtain ⟨⟨e,dir⟩,he⟩ := d
  subst p
  cases dir
  · let K := C (dartStart N (e,false)) (N.start_vertex e)
    let d : DartAt N (dartStart N (e,false)) := ⟨(e,false),rfl⟩
    have hI : K.dart.symm d = (G e).initial := by
      apply K.dart.injective
      rw [K.dart.apply_symm_apply]
      exact Subtype.ext (G e).initial_dart.symm
    have h := projectedNetworkDartRail_initial_germ G ε hε hWidth (e,false)
    change ∀ᶠ q in 𝓝 ((0:I),(0:I)), _ at h
    filter_upwards [h] with q hq
    change _ ∧ projectedNetworkDartRail G ε hε hWidth (e,false) q = _
    unfold originalVertexDartLongitude
    rw [hI]
    have hd : K.dart (G e).initial = d := by
      exact (congrArg K.dart hI).symm.trans (K.dart.apply_symm_apply d)
    have hI' : (C (dartStart N (e,false)) hp).dart.symm ⟨(e,false),rfl⟩ = (G e).initial := hI
    have hd' : (C (dartStart N (e,false)) (N.start_vertex e)).dart (G e).initial =
        (⟨(e,false),rfl⟩ : DartAt N (dartStart N (e,false))) := hd
    simp only [hd',hI'] at hq ⊢
    convert hq using 1 <;> rfl
  · let K := C (dartStart N (e,true)) (N.finish_vertex e)
    let d : DartAt N (dartStart N (e,true)) := ⟨(e,true),rfl⟩
    have hI : K.dart.symm d = (G e).terminal := by
      apply K.dart.injective
      rw [K.dart.apply_symm_apply]
      exact Subtype.ext (G e).terminal_dart.symm
    have h := projectedNetworkDartRail_terminal_germ G ε hε hWidth (e,true)
    have hBase : (originalDartForwardCoordinate true).symm 1 = 0 := by
      change unitInterval.symm 1 = 0
      exact unitInterval.symm_one
    rw [hBase] at h
    filter_upwards [h] with q hq
    change _ ∧ projectedNetworkDartRail G ε hε hWidth (e,true) q = _
    unfold originalVertexDartLongitude
    rw [hI]
    have hd : K.dart (G e).terminal = d := by
      exact (congrArg K.dart hI).symm.trans (K.dart.apply_symm_apply d)
    have hI' : (C (dartStart N (e,true)) hp).dart.symm ⟨(e,true),rfl⟩ = (G e).terminal := hI
    have hd' : (C (dartStart N (e,true)) (N.finish_vertex e)).dart (G e).terminal =
        (⟨(e,true),rfl⟩ : DartAt N (dartStart N (e,true))) := hd
    have hT : (N.finish e-N.start e)-(originalDartRailTravel (e,true) q.1).val =
        (N.finish e-N.start e)*q.1.val := by
      change (N.finish e-N.start e)-(N.finish e-N.start e)*(1-q.1.val) = _
      ring
    simp only [hd',hI',hT] at hq ⊢
    convert hq using 1 <;> rfl

/-- At the incoming end the projected strip is the left side of the
same actual outgoing vertex ray with its reversed longitudinal parameter. -/
theorem projectedNetworkDartRail_finish_at_vertex (p : OrbitSurface Γ) (hp : p ∈ N.vertices)
    (d : DartAt N p) :
    let K := C p hp
    let i := K.dart.symm d
    ∀ᶠ q : I × I in 𝓝 ((1 : I),(0 : I)),
      let z := K.railPoint i true (originalVertexDartLongitude (C := C) p hp d (unitInterval.symm q.1))
        (ε/2*q.2.val)
      z ∈ K.chart.target ∧
        projectedNetworkDartRail G ε hε hWidth (reverseDart N d.val) q = K.chart.symm z := by
  obtain ⟨⟨e,dir⟩,he⟩ := d
  subst p
  cases dir
  · let K := C (dartStart N (e,false)) (N.start_vertex e)
    let d : DartAt N (dartStart N (e,false)) := ⟨(e,false),rfl⟩
    have hI : K.dart.symm d = (G e).initial := by
      apply K.dart.injective
      rw [K.dart.apply_symm_apply]
      exact Subtype.ext (G e).initial_dart.symm
    have h := projectedNetworkDartRail_initial_germ G ε hε hWidth (e,true)
    have hBase : (originalDartForwardCoordinate true).symm 0 = 1 := by
      change unitInterval.symm 0 = 1
      exact unitInterval.symm_zero
    rw [hBase] at h
    filter_upwards [h] with q hq
    change _ ∧ projectedNetworkDartRail G ε hε hWidth (e,true) q = _
    unfold originalVertexDartLongitude
    rw [hI]
    have hd : K.dart (G e).initial = d := by
      exact (congrArg K.dart hI).symm.trans (K.dart.apply_symm_apply d)
    have hI' : (C (dartStart N (e,false)) hp).dart.symm ⟨(e,false),rfl⟩ = (G e).initial := hI
    have hd' : (C (dartStart N (e,false)) (N.start_vertex e)).dart (G e).initial =
        (⟨(e,false),rfl⟩ : DartAt N (dartStart N (e,false))) := hd
    simp only [hd',hI'] at hq ⊢
    convert hq using 1 <;> rfl
  · let K := C (dartStart N (e,true)) (N.finish_vertex e)
    let d : DartAt N (dartStart N (e,true)) := ⟨(e,true),rfl⟩
    have hI : K.dart.symm d = (G e).terminal := by
      apply K.dart.injective
      rw [K.dart.apply_symm_apply]
      exact Subtype.ext (G e).terminal_dart.symm
    have h := projectedNetworkDartRail_terminal_germ G ε hε hWidth (e,false)
    change ∀ᶠ q in 𝓝 ((1:I),(0:I)), _ at h
    filter_upwards [h] with q hq
    change _ ∧ projectedNetworkDartRail G ε hε hWidth (e,false) q = _
    unfold originalVertexDartLongitude
    rw [hI]
    have hd : K.dart (G e).terminal = d := by
      exact (congrArg K.dart hI).symm.trans (K.dart.apply_symm_apply d)
    have hI' : (C (dartStart N (e,true)) hp).dart.symm ⟨(e,true),rfl⟩ = (G e).terminal := hI
    have hd' : (C (dartStart N (e,true)) (N.finish_vertex e)).dart (G e).terminal =
        (⟨(e,true),rfl⟩ : DartAt N (dartStart N (e,true))) := hd
    have hT : (N.finish e-N.start e)-(originalDartRailTravel (e,false) q.1).val =
        (N.finish e-N.start e)*(unitInterval.symm q.1).val := by
      change (N.finish e-N.start e)-(N.finish e-N.start e)*q.1.val =
        (N.finish e-N.start e)*(1-q.1.val)
      ring
    simp only [hd',hI',hT] at hq ⊢
    convert hq using 1 <;> rfl

/-- All original face-walk seams agree for some positive neighborhood
of zero in the common radial coordinate. -/
theorem projectedNetworkDartRail_eventually_glues (d : NetworkDart N) :
    ∀ᶠ r : I in 𝓝 (0 : I), projectedNetworkDartRail G ε hε hWidth d (1,r) =
      projectedNetworkDartRail G ε hε hWidth (R.face N d) (0,r) := by
  let rD := reverseDart N d
  let p := dartStart N rD
  have hp : p ∈ N.vertices := dartStart_mem_vertices rD
  let K := C p hp
  let rD' : DartAt N p := ⟨rD,rfl⟩
  let nD' : DartAt N p := ⟨R.face N d,R.start_eq rD⟩
  let i := K.dart.symm rD'
  have hi : K.dart (finRotate K.n i) = nD' := by
    apply Subtype.ext
    change (K.dart (finRotate K.n i)).val = R.successor rD
    rw [←K.successor i,K.dart.apply_symm_apply]
  have hF := projectedNetworkDartRail_finish_at_vertex G ε hε hWidth p hp rD'
  have hS := projectedNetworkDartRail_start_at_vertex G ε hε hWidth p hp nD'
  have hFMap : Tendsto (fun r : I => ((1 : I),r)) (𝓝 0) (𝓝 ((1 : I),(0 : I))) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hSMap : Tendsto (fun r : I => ((0 : I),r)) (𝓝 0) (𝓝 ((0 : I),(0 : I))) :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hFMap.eventually hF,hSMap.eventually hS] with r hhF hhS
  have hFin := hhF.2
  have hStart := hhS.2
  rw [unitInterval.symm_one,originalVertexDartLongitude_zero] at hFin
  rw [originalVertexDartLongitude_zero] at hStart
  change projectedNetworkDartRail G ε hε hWidth (reverseDart N rD) (1,r) =
    K.chart.symm (K.railPoint i true 0 (ε/2*r.val)) at hFin
  change projectedNetworkDartRail G ε hε hWidth (R.face N d) (0,r) =
    K.chart.symm (K.railPoint (K.dart.symm nD') false 0 (ε/2*r.val)) at hStart
  have hRev : reverseDart N rD = d := (reverseDart N).symm_apply_apply d
  rw [hRev,K.railPoint_seam] at hFin
  rw [hi.symm,K.dart.symm_apply_apply] at hStart
  exact hFin.trans hStart.symm

end WP.V5.Stage1.GeodesicNeighborhood
