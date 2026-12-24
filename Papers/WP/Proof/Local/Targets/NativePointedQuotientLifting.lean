import Papers.WP.Proof.Local.Targets.MeasuredQuotientDefinitions
import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.NativeCover
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.BallMetricRigidity
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.DirectMetric
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IsometricSideArea
import Papers.WP.Proof.Geometry.ProperMeasuredZero.Relations

/-! An isometry of the actual effective PSL quotients lifts to a single
isometry of the original upper half plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.Statements

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.ConformalWitness.CompactTopology
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Stage1.NativeQuotient

variable (C : QuotientClassicalGeometry)

private def nativeProjection (Γ : SurfaceGroup) : ℍ → quotientPointed C Γ := projection Γ

private theorem native_projection_dist_eq (Γ : SurfaceGroup) (z w : ℍ) :
    dist (nativeProjection C Γ z) (nativeProjection C Γ w) = orbitDistance Γ z w :=
  installed_dist_eq Γ (C.geometry Γ) (projection Γ z) (projection Γ w)

private theorem native_projection_dist_le (Γ : SurfaceGroup) (z w : ℍ) :
    dist (nativeProjection C Γ z) (nativeProjection C Γ w) ≤ dist z w := by
  rw [native_projection_dist_eq]
  change Metric.infDist z (MulAction.orbit (Deck Γ) w) ≤ _
  exact Metric.infDist_le_dist_of_mem (MulAction.mem_orbit_self w)

private theorem native_projection_image_ball (Γ : SurfaceGroup) (z : ℍ) (r : ℝ) :
    nativeProjection C Γ '' ball z r = ball (nativeProjection C Γ z) r := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (native_projection_dist_le C Γ w z).trans_lt hw
  · obtain ⟨w,rfl⟩ := projection_surjective Γ x
    intro h
    have hp : orbitDistance Γ z w < r := by
      have hh : dist (nativeProjection C Γ w) (nativeProjection C Γ z) < r := h
      rwa [dist_comm, native_projection_dist_eq] at hh
    obtain ⟨a,ha⟩ := exists_orbitDistance_eq_dist Γ z w
    exact ⟨a • w, by rw [mem_ball,dist_comm,← ha]; exact hp, projection_smul Γ a w⟩

/-- A small actual effective PSL quotient sheet preserves the original
metric of the hyperbolic plane. No lift to SL is needed. -/
theorem native_projection_local_isometry (Γ : SurfaceGroup) (z : ℍ) :
    ∃ r > 0, Isometry (fun w : ball z r => nativeProjection C Γ w.val) := by
  obtain ⟨e,hz,he⟩ := projection_isLocalHomeomorph Γ z
  obtain ⟨R,hR,hBall⟩ := Metric.isOpen_iff.mp e.open_source z hz
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; linarith only [hR]
  refine ⟨r,hr,Isometry.of_dist_eq ?_⟩
  intro x y
  rw [native_projection_dist_eq]
  change orbitDistance Γ x.val y.val = dist x.val y.val
  obtain ⟨a,ha⟩ := exists_orbitDistance_eq_dist Γ x.val y.val
  have hDist : dist x.val (a • y.val) ≤ dist x.val y.val := by
    have h := native_projection_dist_le C Γ x.val y.val
    rwa [native_projection_dist_eq,ha] at h
  have hAz : a • z ∈ ball z R := by
    have h₁ := dist_triangle (a • z) (a • y.val) x.val
    have h₂ := dist_triangle (a • z) x.val z
    have h₃ := dist_triangle x.val z y.val
    have hTranslate : dist (a • z) (a • y.val) = dist z y.val :=
      (isometry_smul ℍ (a : PSL2)).dist_eq z y.val
    rw [hTranslate, dist_comm (a • y.val) x.val] at h₁
    have hx : dist x.val z < r := x.property
    have hy : dist y.val z < r := y.property
    rw [dist_comm z y.val] at h₃
    rw [dist_comm z y.val] at h₁
    change dist (a • z) z < R
    dsimp [r] at hx hy
    linarith only [h₁,h₂,h₃,hx,hy,hDist]
  have hAzEq : a • z = z := e.injOn (hBall hAz) hz (by rw [← he, projection_smul])
  let : IsCancelSMul (Deck Γ) ℍ :=
    WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree Γ.val.group Γ.property.2
  have ha1 : a = 1 := IsCancelSMul.eq_one_of_smul hAzEq
  rwa [ha1,one_smul] at ha

variable {Γ Δ : SurfaceGroup}
  (F : quotientPointed C Γ ≃ᵢ quotientPointed C Δ)

private theorem native_quotient_local_lift (z w : ℍ) (hw : nativeProjection C Δ w = F (nativeProjection C Γ z)) :
    ∃ r > 0, ∃ E : ℍ ≃ᵢ ℍ, E z = w ∧ ∀ y ∈ ball z r,
      nativeProjection C Δ (E y) = F (nativeProjection C Γ y) := by
  obtain ⟨a,ha,hA⟩ := native_projection_local_isometry C Γ z
  obtain ⟨b,hb,hB⟩ := native_projection_local_isometry C Δ w
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  have hA' : ball z r ⊆ ball z a := ball_subset_ball (min_le_left _ _)
  have hImage (y : ball z r) : F (nativeProjection C Γ y.val) ∈ nativeProjection C Δ '' ball w b := by
    rw [native_projection_image_ball,mem_ball,hw,F.dist_eq]
    exact ((native_projection_dist_le C Γ y.val z).trans_lt y.property).trans_le (min_le_right _ _)
  choose f hf hProj using hImage
  have hF : Isometry f := isometry_iff_dist_eq.mpr (by
    intro y v
    have hRead := hB.dist_eq ⟨f y,hf y⟩ ⟨f v,hf v⟩
    change dist (nativeProjection C Δ (f y)) (nativeProjection C Δ (f v)) = _ at hRead
    rw [hProj,hProj,F.dist_eq] at hRead
    exact hRead.symm.trans (hA.dist_eq ⟨y.val,hA' y.property⟩ ⟨v.val,hA' v.property⟩))
  obtain ⟨E,hE⟩ := hyperbolic_isometry_extends_open isOpen_ball f hF
  let y₀ : ball z r := ⟨z,mem_ball_self hr⟩
  refine ⟨r,hr,E,?_,?_⟩
  · rw [show E z = f y₀ from hE y₀]
    have he : (⟨f y₀,hf y₀⟩ : ball w b) = ⟨w,mem_ball_self hb⟩ :=
      hB.injective ((hProj y₀).trans hw.symm)
    exact congrArg Subtype.val he
  · intro y hy
    exact (congrArg (nativeProjection C Δ) (hE ⟨y,hy⟩)).trans (hProj ⟨y,hy⟩)

private theorem continuous_nativeProjection (Γ : SurfaceGroup) :
    Continuous (nativeProjection C Γ) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa only [NNReal.coe_one,one_mul] using native_projection_dist_le C Γ x y).continuous

/-- A pointed isometry between actual native quotients lifts to a pointed
full hyperbolic isometry agreeing on the entire original cover. -/
theorem native_quotient_isometry_lift (o w : ℍ)
    (hF : F (nativeProjection C Γ o) = nativeProjection C Δ w) :
    ∃ E : ℍ ≃ᵢ ℍ, E o = w ∧ ∀ y,
      nativeProjection C Δ (E y) = F (nativeProjection C Γ y) := by
  obtain ⟨s,hs,E,hE,hSheet⟩ := native_quotient_local_lift C F o w hF.symm
  let Z := {y | nativeProjection C Δ (E y) = F (nativeProjection C Γ y)}
  have hZ : IsClosed Z := isClosed_eq
    ((continuous_nativeProjection C Δ).comp E.continuous)
    (F.continuous.comp (continuous_nativeProjection C Γ))
  have hClosedInterior : IsClosed (interior Z) := by
    rw [← closure_eq_iff_isClosed]
    apply Subset.antisymm ?_ subset_closure
    intro z hz
    have hzZ : z ∈ Z := closure_minimal interior_subset hZ hz
    obtain ⟨a,ha,G,hG,hLocal⟩ := native_quotient_local_lift C F z (E z) hzZ
    obtain ⟨b,hb,hinj⟩ := native_projection_local_isometry C Δ (E z)
    let U := ball z a ∩ (E ⁻¹' ball (E z) b ∩ G ⁻¹' ball (E z) b)
    have hU : IsOpen U := isOpen_ball.inter
      ((isOpen_ball.preimage E.continuous).inter (isOpen_ball.preimage G.continuous))
    have hzU : z ∈ U := ⟨mem_ball_self ha, mem_ball_self hb, by
      change G z ∈ ball (E z) b
      rw [hG]
      exact mem_ball_self hb⟩
    have hNonempty : (U ∩ interior Z).Nonempty := by
      obtain ⟨x,hxU,hxZ⟩ := mem_closure_iff_nhds.mp hz U (hU.mem_nhds hzU)
      exact ⟨x,hxU,hxZ⟩
    have hMap : (fun x : ℍ => E x) = fun x => G x := by
      apply hyperbolic_isometry_ext_of_eqOn_open _ _ E.isometry G.isometry
        (hU.inter isOpen_interior) hNonempty
      intro u hu
      have huZ : u ∈ Z := interior_subset hu.2
      have hComp : (⟨E u,hu.1.2.1⟩ : ball (E z) b) = ⟨G u,hu.1.2.2⟩ :=
        hinj.injective (huZ.trans (hLocal u hu.1.1).symm)
      exact congrArg Subtype.val hComp
    have hSub : U ⊆ Z := by
      intro u hu
      change nativeProjection C Δ (E u) = _
      rw [congrFun hMap u]
      exact hLocal u hu.1
    exact interior_maximal hSub hU hzU
  have hInterior : (interior Z).Nonempty :=
    ⟨o, interior_maximal hSheet isOpen_ball (mem_ball_self hs)⟩
  have hAll : interior Z = univ :=
    IsClopen.eq_univ ⟨hClosedInterior,isOpen_interior⟩ hInterior
  refine ⟨E,hE,fun y => ?_⟩
  have hy : y ∈ interior Z := by rw [hAll]; exact mem_univ y
  exact (show y ∈ Z from interior_subset hy)

/-- If two actual upstairs isometries have the same quotient projection,
they differ by one literal deck element everywhere. -/
theorem native_equal_projection_deck (Δ : SurfaceGroup) (f g : ℍ → ℍ)
    (hf : Isometry f) (hg : Isometry g)
    (h : ∀ y, nativeProjection C Δ (f y) = nativeProjection C Δ (g y)) :
    ∃ b : Deck Δ, ∀ y, g y = b • f y := by
  obtain ⟨b,hb⟩ := (projection_eq_iff Δ (f UpperHalfPlane.I) (g UpperHalfPlane.I)).mp
    (h UpperHalfPlane.I)
  obtain ⟨r,hr,hinj⟩ := native_projection_local_isometry C Δ (g UpperHalfPlane.I)
  let k (y : ℍ) := b • f y
  have hk : Isometry k := (isometry_smul ℍ (b : PSL2)).comp hf
  let U := g ⁻¹' ball (g UpperHalfPlane.I) r ∩ k ⁻¹' ball (g UpperHalfPlane.I) r
  have hU : IsOpen U := (isOpen_ball.preimage hg.continuous).inter
    (isOpen_ball.preimage hk.continuous)
  have hOwn : UpperHalfPlane.I ∈ U := ⟨mem_ball_self hr, by
    change b • f UpperHalfPlane.I ∈ ball (g UpperHalfPlane.I) r
    rw [hb]
    exact mem_ball_self hr⟩
  have hEq : g = k := by
    apply hyperbolic_isometry_ext_of_eqOn_open _ _ hg hk hU ⟨_,hOwn⟩
    intro y hy
    have hP : nativeProjection C Δ (g y) = nativeProjection C Δ (k y) := by
      change projection Δ (g y) = projection Δ (b • f y)
      rw [projection_smul]
      exact (h y).symm
    have hComp : (⟨g y,hy.1⟩ : ball (g UpperHalfPlane.I) r) = ⟨k y,hy.2⟩ :=
      hinj.injective hP
    exact congrArg Subtype.val hComp
  exact ⟨b, congrFun hEq⟩

open WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.MeasuredGeometry
open MeasureTheory

private theorem deck_element_transport (E : DeckIsometry)
    (hE : ∀ y, nativeProjection C Δ (E y) = F (nativeProjection C Γ y)) (a : Deck Γ) :
    ∃ b : Deck Δ, ∀ y, E (a • y) = b • E y := by
  apply native_equal_projection_deck C Δ E (fun y => E (a • y)) E.isometry
    (E.isometry.comp (isometry_smul ℍ (a : PSL2)))
  intro y
  rw [hE, hE]
  congr 1
  exact projection_smul Γ a y |>.symm

/-- The pointed metric quotient comparison identifies the entire native deck
group by full hyperbolic conjugacy, including orientation reversal. -/
theorem native_pointed_quotient_deck_conjugacy
    (hRoot : F (quotientPointed C Γ).root = (quotientPointed C Δ).root) :
    ∃ E : DeckIsometry, E UpperHalfPlane.I = UpperHalfPlane.I ∧ IsometricDeckConjugacy Γ Δ E := by
  obtain ⟨E,hI,hE⟩ := native_quotient_isometry_lift C F UpperHalfPlane.I UpperHalfPlane.I hRoot
  have hInv (y : ℍ) : nativeProjection C Γ (E.symm y) = F.symm (nativeProjection C Δ y) := by
    apply F.injective
    rw [F.apply_symm_apply, ← hE, E.apply_symm_apply]
  refine ⟨E,hI,?_⟩
  ext u
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    let a' : Deck Γ := ⟨a,ha⟩
    obtain ⟨b,hb⟩ := deck_element_transport C F E hE a'
    refine ⟨b.val,b.property,?_⟩
    apply IsometryEquiv.ext
    intro y
    change b • y = E (a' • E.symm y)
    rw [hb, E.apply_symm_apply]
  · rintro ⟨b,hb,rfl⟩
    let b' : Deck Δ := ⟨b,hb⟩
    obtain ⟨a,ha⟩ := deck_element_transport C F.symm E.symm hInv b'
    refine ⟨pslToIsometryHom a.val,⟨a.val,a.property,rfl⟩,?_⟩
    apply IsometryEquiv.ext
    intro y
    change E (a • E.symm y) = b' • y
    rw [← ha, E.apply_symm_apply]

/-- Full deck conjugacy preserves the original pointed quotient class
using the literal Dirichlet measure on each native action. -/
theorem native_quotientClass_eq_of_deck_conjugacy (Γ Δ : SurfaceGroup) (E : DeckIsometry)
    (h : IsometricDeckConjugacy Γ Δ E) (hI : E UpperHalfPlane.I = UpperHalfPlane.I) :
    quotientClass C Γ = quotientClass C Δ := by
  let f : OrbitSurface Γ ≃ₜ OrbitSurface Δ := isometricQuotientHomeomorph h
  let e : quotientPointed C Γ ≃ᵢ quotientPointed C Δ :=
    ⟨f.toEquiv, Isometry.of_dist_eq (by
      intro x y
      have hΔ := installed_dist_eq Δ (C.geometry Δ) (f x) (f y)
      have hΓ := installed_dist_eq Γ (C.geometry Γ) x y
      exact hΔ.trans ((quotientDistance_isometricQuotientMap h x y).trans hΓ.symm))⟩
  refine Quot.sound ⟨e, ?_, ?_⟩
  · change projection Δ (E UpperHalfPlane.I) = projection Δ UpperHalfPlane.I
    rw [hI]
  · change (area Γ).map f = area Δ
    have hFM : Measurable f := f.continuous.measurable
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hFM hs]
    let A := dirichletDomain Γ ∩ projection Γ ⁻¹' (f ⁻¹' s)
    have hA : MeasurableSet A :=
      (measurable_dirichletDomain Γ).inter (hs.preimage (hFM.comp (measurable_projection Γ)))
    have hImg : projection Γ '' A = f ⁻¹' s := by
      ext q
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact hu.2
      · intro hq
        have hq' : q ∈ projection Γ '' dirichletDomain Γ := by
          rw [native_dirichletDomain_image Γ]
          exact mem_univ q
        obtain ⟨u,hu,rfl⟩ := hq'
        exact ⟨u,⟨hu,hq⟩,rfl⟩
    have hAinj : InjOn (projection Γ) A := (dirichletDomain_injOn Γ).mono inter_subset_left
    have hImgΔ : projection Δ '' (E '' A) = s := by
      rw [image_image]
      calc
        _ = f '' (projection Γ '' A) := by rw [image_image]; rfl
        _ = f '' (f ⁻¹' s) := by rw [hImg]
        _ = s := image_preimage_eq s f.surjective
    have hB : MeasurableSet (E '' A) := E.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hA
    have hBinj : InjOn (projection Δ) (E '' A) := by
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
      apply congrArg E
      apply hAinj hu hv
      exact f.injective he
    rw [← hImg, ← hImgΔ, native_area_image Γ hA hAinj, native_area_image Δ hB hBinj]
    have hm := (hyperbolic_isometry_measurePreserving E E.isometry).measure_preimage hB.nullMeasurableSet
    rwa [Set.preimage_image_eq A E.injective] at hm

end WP.V5.Local.Statements
