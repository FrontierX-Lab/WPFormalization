import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaCuspGluing

/-! Local smoothness and derivative control of the glued original cusp cutoff
on the original half-plane lifts. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set _root_.Topology
open scoped _root_.Topology UpperHalfPlane MatrixGroups
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4)

private theorem eventually_plane_of_upper {z : ℍ} {P : Plane → Prop}
    (h : ∀ᶠ x : ℍ in 𝓝 z, P (x.re, x.im)) : ∀ᶠ p in 𝓝 (z.re, z.im), P p := by
  have hemb : IsOpenEmbedding (fun x : ℍ => (x.re, x.im)) :=
    Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding.comp UpperHalfPlane.isOpenEmbedding_coe
  rw [← hemb.map_nhds_eq z]
  exact h

def orbitCuspCutoffLift (w : ℝ) (n : ℕ) (p : Plane) : ℝ :=
  if hp : 0 < p.2 then orbitCuspCutoff Γ e he hequarter w n
    (OrbitSurface.projection Γ ⟨⟨p.1, p.2⟩, hp⟩) else 1

theorem orbitCuspCutoffLift_coords (w : ℝ) (n : ℕ) (z : ℍ) :
    orbitCuspCutoffLift Γ e he hequarter w n (z.re, z.im) =
      orbitCuspCutoff Γ e he hequarter w n (OrbitSurface.projection Γ z) := by
  simp only [orbitCuspCutoffLift, dite_eq_left z.im_pos]
  rfl

private theorem orbitCuspCutoff_project_inTail (w : ℝ) (n : ℕ)
    (c : ParabolicCuspClass Γ) (z : ℍ)
    (hz : z ∈ displacementRegion (cuspClassPrimitive Γ c).val e) :
    orbitCuspCutoff Γ e he hequarter w n (OrbitSurface.projection Γ z) =
      framedCuspLogCutoff (cuspClassFrame Γ c)⁻¹ w
        (orbitCuspCutoffHeight Γ e c n) (z.re, z.im) := by
  have hx : OrbitSurface.projection Γ z ∈ cuspClassRegionAt Γ e c := by
    rw [cuspClassRegionAt_representative]
    exact ⟨z, hz, rfl⟩
  have hh := (displacementRegion_coordinate_height (cuspClassFrame Γ c)
    (cuspClassPrimitive Γ c).val (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
    (cuspClassShift_ne_zero Γ c) e he z).mp hz
  let t : AddCircle (cuspClassShift Γ c) × Ici (cuspCutHeight (cuspClassShift Γ c) e) :=
    (((cuspCoordinates (cuspClassFrame Γ c) z).1 : AddCircle (cuspClassShift Γ c)),
      ⟨(cuspCoordinates (cuspClassFrame Γ c) z).2, hh.le⟩)
  have ht : orbitCuspTailChart Γ e he hequarter c t =
      ⟨OrbitSurface.projection Γ z, subset_closure hx⟩ :=
    Subtype.ext (orbitCuspTailChart_project Γ e he hequarter c z hh.le)
  rw [orbitCuspCutoff_of_mem Γ e he hequarter w n c _ hx, orbitCuspCutoffInTail,
    ← ht, Homeomorph.symm_apply_apply, framedCuspLogCutoff_value]
  simp only [cuspLogCutoff, Real.log_exp]
  rfl

private theorem orbitCuspCutoffLift_locally_framed (w : ℝ) (z : ℍ) (c : ParabolicCuspClass Γ)
    (hz : OrbitSurface.projection Γ z ∈ cuspClassRegionAt Γ e c) :
    ∃ A : SL(2, ℝ), ∀ n : ℕ, (orbitCuspCutoffLift Γ e he hequarter w n) =ᶠ[𝓝 (z.re, z.im)]
      framedCuspLogCutoff A w (orbitCuspCutoffHeight Γ e c n) := by
  rw [cuspClassRegionAt_representative] at hz
  obtain ⟨x, hx, hproj⟩ := hz
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ x z).mp hproj
  change (a : SL(2, ℝ)) • x = z at ha
  let A : SL(2, ℝ) := (cuspClassFrame Γ c)⁻¹ * (a : SL(2, ℝ))⁻¹
  refine ⟨A, fun n => eventually_plane_of_upper ?_⟩
  have hmem : (a : SL(2, ℝ))⁻¹ • z ∈ displacementRegion (cuspClassPrimitive Γ c).val e := by
    rw [← ha]
    simpa only [inv_smul_smul] using hx
  have hleft : Continuous (fun p : ℍ => (a : SL(2, ℝ))⁻¹ • p) :=
    (isometry_smul ℍ (a : SL(2, ℝ))⁻¹).continuous
  have hnear := (hleft.tendsto z).eventually
    ((isOpen_displacementRegion (cuspClassPrimitive Γ c).val e).mem_nhds hmem)
  filter_upwards [hnear] with y hy
  have hdeck : OrbitSurface.projection Γ ((a : SL(2, ℝ))⁻¹ • y) = OrbitSurface.projection Γ y :=
    OrbitSurface.projection_smul Γ a⁻¹ y
  rw [orbitCuspCutoffLift_coords, ← hdeck,
    orbitCuspCutoff_project_inTail Γ e he hequarter w n c _ hy, framedCuspLogCutoff_value,
    framedCuspLogCutoff_value, show A • y = (cuspClassFrame Γ c)⁻¹ • ((a : SL(2, ℝ))⁻¹ • y) from
      mul_smul _ _ _]

private theorem orbitCuspCutoffLift_locally_one [Finite (ParabolicCuspClass Γ)]
    (w : ℝ) (hw : 0 < w) (n : ℕ) (z : ℍ)
    (hz : ¬ ∃ c, OrbitSurface.projection Γ z ∈ cuspClassRegionAt Γ e c) :
    (orbitCuspCutoffLift Γ e he hequarter w n) =ᶠ[𝓝 (z.re, z.im)] (fun _ => 1) := by
  let T := ⋃ c, orbitCuspTall Γ e he hequarter c (orbitCuspCutoffHeight Γ e c n)
  have hT : IsClosed T := isClosed_iUnion_of_finite fun c =>
    isClosed_orbitCuspTall Γ e he hequarter c _
  have hzT : OrbitSurface.projection Γ z ∈ Tᶜ := by
    intro hm
    obtain ⟨c, hc⟩ := mem_iUnion.mp hm
    apply hz
    refine ⟨c, orbitCuspTall_subset Γ e he hequarter c ?_ hc⟩
    unfold orbitCuspCutoffHeight
    linarith [Nat.cast_nonneg (α := ℝ) n]
  apply eventually_plane_of_upper
  filter_upwards [(OrbitSurface.continuous_projection Γ).tendsto z |>.eventually
    (hT.isOpen_compl.mem_nhds hzT)] with y hy
  rw [orbitCuspCutoffLift_coords]
  exact orbitCuspCutoff_eq_one_off_tall Γ e he hequarter w hw n _ hy

theorem orbitCuspCutoffLift_contDiffOn [Finite (ParabolicCuspClass Γ)]
    (w : ℝ) (hw : 0 < w) (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (orbitCuspCutoffLift Γ e he hequarter w n) upperPlane := by
  have hopen : IsOpen (upperPlane : Set Plane) := isOpen_lt continuous_const continuous_snd
  apply hopen.contDiffOn_iff.mpr
  intro p hp
  let z : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
  change ContDiffAt ℝ (⊤ : ℕ∞) (orbitCuspCutoffLift Γ e he hequarter w n) (z.re, z.im)
  by_cases hz : ∃ c, OrbitSurface.projection Γ z ∈ cuspClassRegionAt Γ e c
  · obtain ⟨c, hc⟩ := hz
    obtain ⟨A, hA⟩ := orbitCuspCutoffLift_locally_framed Γ e he hequarter w z c hc
    exact ((framedCuspLogCutoff_contDiffOn A w _).contDiffAt
      (hopen.mem_nhds hp)).congr_of_eventuallyEq (hA n)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (orbitCuspCutoffLift_locally_one Γ e he hequarter w hw n z hz)

/-- The hyperbolic bound on a framed radial cutoff is inherited by the
cutoff glued on the original orbit surface. -/
theorem orbitCuspCutoffLift_energy_le_of_frame_bound [Finite (ParabolicCuspClass Γ)]
    (w : ℝ) (hw : 0 < w) (B : ℝ) (hB : 0 ≤ B)
    (hframe : ∀ (A : SL(2, ℝ)) (h : ℝ) (z : ℍ),
      (z.im * testX (framedCuspLogCutoff A w h) (z.re, z.im)) ^ 2 +
        (z.im * testY (framedCuspLogCutoff A w h) (z.re, z.im)) ^ 2 ≤ B)
    (n : ℕ) (z : ℍ) :
    (z.im * testX (orbitCuspCutoffLift Γ e he hequarter w n) (z.re, z.im)) ^ 2 +
      (z.im * testY (orbitCuspCutoffLift Γ e he hequarter w n) (z.re, z.im)) ^ 2 ≤ B := by
  by_cases hz : ∃ c, OrbitSurface.projection Γ z ∈ cuspClassRegionAt Γ e c
  · obtain ⟨c, hc⟩ := hz
    obtain ⟨A, hA⟩ := orbitCuspCutoffLift_locally_framed Γ e he hequarter w z c hc
    simpa only [testX, testY, (hA n).fderiv_eq (𝕜 := ℝ)] using!
      hframe A (orbitCuspCutoffHeight Γ e c n) z
  · have heq := (orbitCuspCutoffLift_locally_one Γ e he hequarter w hw n z hz).fderiv_eq (𝕜 := ℝ)
    simpa [testX, testY, heq] using hB

theorem orbitCuspCutoffLift_energy_le [Finite (ParabolicCuspClass Γ)]
    (w : ℝ) (hw : 0 < w)
    (hframe : ∀ (A : SL(2, ℝ)) (h : ℝ) (z : ℍ),
      (z.im * testX (framedCuspLogCutoff A w h) (z.re, z.im)) ^ 2 +
        (z.im * testY (framedCuspLogCutoff A w h) (z.re, z.im)) ^ 2 ≤ 1)
    (n : ℕ) (z : ℍ) :
    (z.im * testX (orbitCuspCutoffLift Γ e he hequarter w n) (z.re, z.im)) ^ 2 +
      (z.im * testY (orbitCuspCutoffLift Γ e he hequarter w n) (z.re, z.im)) ^ 2 ≤ 1 :=
  orbitCuspCutoffLift_energy_le_of_frame_bound Γ e he hequarter w hw 1 zero_le_one hframe n z

/-- Beyond the transition interval the literal quotient cutoff is zero. -/
theorem orbitCuspCutoff_zero_above (w : ℝ) (hw : 0 < w) (n : ℕ)
    (c : ParabolicCuspClass Γ) (z : ℍ)
    (hz : z ∈ displacementRegion (cuspClassPrimitive Γ c).val e)
    (hh : orbitCuspCutoffHeight Γ e c n + w ≤ (cuspCoordinates (cuspClassFrame Γ c) z).2) :
    orbitCuspCutoff Γ e he hequarter w n (OrbitSurface.projection Γ z) = 0 := by
  rw [orbitCuspCutoff_project_inTail Γ e he hequarter w n c z hz, framedCuspLogCutoff_value]
  exact cuspLogCutoff_eq_zero hw _ hh

/-- Both derivatives vanish off the closed family of transition tails. -/
theorem orbitCuspCutoffLift_deriv_zero_off_tall [Finite (ParabolicCuspClass Γ)]
    (w : ℝ) (hw : 0 < w) (n : ℕ) (z : ℍ)
    (hz : OrbitSurface.projection Γ z ∉ ⋃ c, orbitCuspTall Γ e he hequarter c
      (orbitCuspCutoffHeight Γ e c n)) :
    testX (orbitCuspCutoffLift Γ e he hequarter w n) (z.re, z.im) = 0 ∧
      testY (orbitCuspCutoffLift Γ e he hequarter w n) (z.re, z.im) = 0 := by
  have hT := isClosed_iUnion_of_finite fun c => isClosed_orbitCuspTall Γ e he hequarter c
    (orbitCuspCutoffHeight Γ e c n)
  have H : orbitCuspCutoffLift Γ e he hequarter w n =ᶠ[𝓝 (z.re, z.im)] (fun _ => 1) := by
    apply eventually_plane_of_upper
    filter_upwards [(OrbitSurface.continuous_projection Γ).tendsto z |>.eventually
      (hT.isOpen_compl.mem_nhds hz)] with y hy
    rw [orbitCuspCutoffLift_coords]
    exact orbitCuspCutoff_eq_one_off_tall Γ e he hequarter w hw n _ hy
  simp [testX, testY, H.fderiv_eq (𝕜 := ℝ)]

theorem orbitCuspCutoffLift_eventually_one [Finite (ParabolicCuspClass Γ)]
    (w : ℝ) (hw : 0 < w) (z : ℍ) :
    ∀ᶠ n : ℕ in atTop, orbitCuspCutoffLift Γ e he hequarter w n (z.re, z.im) = 1 ∧
      testX (orbitCuspCutoffLift Γ e he hequarter w n) (z.re, z.im) = 0 ∧
      testY (orbitCuspCutoffLift Γ e he hequarter w n) (z.re, z.im) = 0 := by
  have htail n (h : orbitCuspCutoffLift Γ e he hequarter w n =ᶠ[𝓝 (z.re, z.im)] (fun _ => 1)) :
      orbitCuspCutoffLift Γ e he hequarter w n (z.re, z.im) = 1 ∧
        testX (orbitCuspCutoffLift Γ e he hequarter w n) (z.re, z.im) = 0 ∧
        testY (orbitCuspCutoffLift Γ e he hequarter w n) (z.re, z.im) = 0 := by
    exact ⟨h.eq_of_nhds, by simp [testX, h.fderiv_eq (𝕜 := ℝ)],
      by simp [testY, h.fderiv_eq (𝕜 := ℝ)]⟩
  by_cases hz : ∃ c, OrbitSurface.projection Γ z ∈ cuspClassRegionAt Γ e c
  · obtain ⟨c, hc⟩ := hz
    obtain ⟨A, hA⟩ := orbitCuspCutoffLift_locally_framed Γ e he hequarter w z c hc
    obtain ⟨N, hN⟩ := exists_nat_ge (Real.log (A • z).im - cuspCutHeight (cuspClassShift Γ c) e)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have ht : Real.log (A • z).im < orbitCuspCutoffHeight Γ e c n := by
      unfold orbitCuspCutoffHeight
      linarith
    apply htail n ((hA n).trans ?_)
    apply eventually_plane_of_upper
    have hlog : Continuous (fun y : ℍ => Real.log (A • y).im) :=
      (UpperHalfPlane.continuous_im.comp (isometry_smul ℍ A).continuous).log
        (fun _ => UpperHalfPlane.im_ne_zero _)
    filter_upwards [(hlog.tendsto z).eventually (Iio_mem_nhds ht)] with y hy
    rw [framedCuspLogCutoff_value]
    exact cuspLogCutoff_eq_one hw _ (le_of_lt hy)
  · exact Eventually.of_forall fun n => htail n
      (orbitCuspCutoffLift_locally_one Γ e he hequarter w hw n z hz)

end WP.Spectral.RelativeGeodesic
