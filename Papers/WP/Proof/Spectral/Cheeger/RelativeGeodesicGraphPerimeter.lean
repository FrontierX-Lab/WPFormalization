import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.ActualDomainInjectiveCell
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiPerimeter
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSeamLength

/-! A relative perimeter test for a curved graph in an actual Fermi chart.
The vertical translation moves the separating graph to the zero section
without changing Euclidean parameter area or normal hyperbolic speed. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.FermiCollar WP.Analysis.RelaxedCheeger
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

private def graphShear (g : ℝ → ℝ) (hg : Continuous g) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1 + g p.2, p.2)
  invFun p := (p.1 - g p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := (continuous_fst.add (hg.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (hg.comp continuous_snd)).prodMk continuous_snd

private theorem graphShear_volume (g : ℝ → ℝ) (hg : Continuous g) :
    MeasurePreserving (graphShear g hg) volume volume := by
  let f := graphShear g hg
  refine ⟨f.continuous.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply f.continuous.measurable hS, Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_apply_symm (f.continuous.measurable hS), Measure.prod_apply_symm hS]
  apply lintegral_congr
  intro t
  let P := (fun x : ℝ => (x, t)) ⁻¹' S
  have hP : MeasurableSet P := (measurable_id.prodMk measurable_const) hS
  have htrans := (measurePreserving_add_right (volume : Measure ℝ) (g t))
  have hmap := congrArg (fun μ : Measure ℝ => μ P) htrans.map_eq
  rw [Measure.map_apply htrans.measurable hP] at hmap
  exact hmap

/-- A strip around a graph in a genuine hyperbolic Fermi frame.
Its zero section is the lifted graph and each radial fiber has unit speed. -/
def fermiGraphTube (A : SL(2, ℝ)) (ell : ℝ) (g : ℝ → ℝ)
    (p : ℝ × ℝ) : ℍ :=
  A • fermiPoint (p.1 + g p.2) (ell * p.2)

/-- The actual Fermi graph tube is an ambient homeomorphism. -/
def fermiGraphTubeHomeomorph (A : SL(2, ℝ)) (ell : ℝ) (hell : ell ≠ 0)
    (g : ℝ → ℝ) (hg : Continuous g) : (ℝ × ℝ) ≃ₜ ℍ :=
  (graphShear g hg).trans ((physicalFermiHomeomorph ell hell).trans (Homeomorph.smul A))

@[simp] theorem fermiGraphTubeHomeomorph_apply (A : SL(2, ℝ)) (ell : ℝ) (hell : ell ≠ 0)
    (g : ℝ → ℝ) (hg : Continuous g) (p : ℝ × ℝ) :
    fermiGraphTubeHomeomorph A ell hell g hg p = fermiGraphTube A ell g p := rfl

/-- Any uniform lower density on a graph strip transports to the same original
area on the bordered quotient, restricted to the image of that strip. -/
theorem fermi_graph_tube_area_lower_bound
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (base : C)
    (A : SL(2, ℝ)) {ell : ℝ} (hell : 0 < ell)
    (g : ℝ → ℝ) (hg : Continuous g) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hSC : fermiGraphTube A ell g '' S ⊆ C)
    (hinj : InjOn (OrbitSurface.projection Γ ∘ fermiGraphTube A ell g) S)
    {m : ℝ} (hm : ∀ p ∈ S, m ≤ ell * Real.cosh (p.1 + g p.2)) :
    ENNReal.ofReal m • Measure.map (projection Γ C base ∘ fermiGraphTube A ell g)
      (volume.restrict S) ≤
      (canonicalArea Γ C).restrict ((projection Γ C base ∘ fermiGraphTube A ell g) '' S) := by
  let shear := graphShear g hg
  let f := (physicalFermiHomeomorph ell hell.ne').trans (Homeomorph.smul A)
  let e := fermiGraphTubeHomeomorph A ell hell.ne' g hg
  let V := shear '' S
  have he : (e : (ℝ × ℝ) → ℍ) = fermiGraphTube A ell g := funext
    (fermiGraphTubeHomeomorph_apply A ell hell.ne' g hg)
  have hV : MeasurableSet V := shear.measurableEmbedding.measurableSet_image.mpr hS
  have hmeasure :
      Measure.map shear ((volume : Measure (ℝ × ℝ)).restrict S) = volume.restrict V := by
    have hsvol : Measure.map shear volume = volume := (graphShear_volume g hg).map_eq
    conv_rhs => rw [← hsvol, shear.measurableEmbedding.restrict_map,
      shear.injective.preimage_image]
  have hA : MeasurePreserving (fun z : ℍ => A • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ A) volume
  have hf : MeasurePreserving f (physicalFermiArea ell) volume :=
    hA.comp (physicalFermiHomeomorph_measurePreserving ell hell)
  have hmapf : Measure.map f ((physicalFermiArea ell).restrict V) = volume.restrict (f '' V) := by
    rw [← hf.map_eq, f.measurableEmbedding.restrict_map, f.injective.preimage_image]
  have hscale : ENNReal.ofReal m • ((volume : Measure (ℝ × ℝ)).restrict V) ≤
      (physicalFermiArea ell).restrict V := by
    rw [← withDensity_const, physicalFermiArea, restrict_withDensity hV]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hV] with p hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ENNReal.ofReal_le_ofReal (hm q hq)
  have hmap := Measure.map_mono hscale f.continuous.measurable
  rw [Measure.map_smul _ f.continuous.measurable.aemeasurable, hmapf, ← hmeasure,
    Measure.map_map f.continuous.measurable shear.continuous.measurable] at hmap
  have hFV : f '' V = e '' S := by rw [Set.image_image]; rfl
  have heS : MeasurableSet (e '' S) := e.measurableEmbedding.measurableSet_image.mpr hS
  have hinj' : InjOn (OrbitSurface.projection Γ) (e '' S) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    exact congrArg e (hinj hp hq (by simpa only [Function.comp_apply, ← he] using h))
  have hdom := actual_domain_projection_injective_piece Γ C hInv hc base heS
    (by simpa only [he] using hSC) hinj'
  rw [hFV] at hmap
  change ENNReal.ofReal m • Measure.map e (volume.restrict S) ≤
    volume.restrict (e '' S) at hmap
  have hout := Measure.map_mono hmap hdom.measurable
  rw [Measure.map_smul _ hdom.measurable.aemeasurable, Measure.map_map hdom.measurable
    e.continuous.measurable, hdom.map_eq] at hout
  simpa only [he, Set.image_image, Function.comp_def] using hout

private def clamp (a b s : ℝ) : ℝ := min b (max a s)

private theorem clamp_lipschitz (a b : ℝ) : LipschitzWith 1 (clamp a b) :=
  (LipschitzWith.id.const_max a).const_min b

private theorem clamp_mem {a b : ℝ} (hab : a ≤ b) (s : ℝ) : clamp a b s ∈ Icc a b :=
  ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩

private theorem clamp_eq {a b s : ℝ} (h : s ∈ Icc a b) : clamp a b s = s := by
  simp [clamp, max_eq_right h.1, min_eq_right h.2]

/-- A graph strip over an arbitrary measurable angular set transports a
localized area contribution and has unit normal speed with prescribed sides. -/
theorem exists_fermi_graph_transverse_tube
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (base : C)
    (A : SL(2, ℝ)) {ell : ℝ} (hell : 0 < ell)
    (g : ℝ → ℝ) (hg : Continuous g) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {T : Set ℝ} (hT : MeasurableSet T)
    (hC : fermiGraphTube A ell g '' (Icc a b ×ˢ T) ⊆ C)
    (hinj : InjOn (OrbitSurface.projection Γ ∘ fermiGraphTube A ell g) (Ioc a b ×ˢ T))
    {D : Set (Space Γ C)}
    (hleft : ∀ t ∈ T, ∀ r ∈ Ioo a 0,
      projection Γ C base (fermiGraphTube A ell g (r, t)) ∉ D)
    (hright : ∀ t ∈ T, ∀ r ∈ Ioo 0 b,
      projection Γ C base (fermiGraphTube A ell g (r, t)) ∈ D)
    {m : ℝ} (hm : ∀ p ∈ Ioc a b ×ˢ T, m ≤ ell * Real.cosh (p.1 + g p.2)) :
    ∃ Ψ : ℝ × ℝ → Space Γ C, Measurable Ψ ∧
      ENNReal.ofReal m • ((volume.restrict (Ioc a b)).prod (volume.restrict T)).map Ψ ≤
        (canonicalArea Γ C).restrict
          ((projection Γ C base ∘ fermiGraphTube A ell g) '' (Ioc a b ×ˢ T)) ∧
      (∀ t ∈ T, LipschitzWith 1 (fun s => Ψ (s, t))) ∧
      (∀ t ∈ T, ∀ r ∈ Ioo a 0, Ψ (r, t) ∉ D) ∧
      (∀ t ∈ T, ∀ r ∈ Ioo 0 b, Ψ (r, t) ∈ D) := by
  let S := Ioc a b ×ˢ T
  let Ψ₀ := projection Γ C base ∘ fermiGraphTube A ell g
  let Ψ : ℝ × ℝ → Space Γ C := fun p => Ψ₀ (clamp a b p.1, p.2)
  let ν := volume.restrict T
  have hS : MeasurableSet S := measurableSet_Ioc.prod hT
  have hΨ₀ : Measurable Ψ₀ := (actual_domain_projection_measurable Γ C hInv hc base).comp
    ((fermiGraphTubeHomeomorph A ell hell.ne' g hg).continuous.measurable)
  have hΨ : Measurable Ψ := hΨ₀.comp
    (((clamp_lipschitz a b).continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  have hprod : (volume.restrict (Ioc a b)).prod ν = volume.restrict S := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  have harea : ENNReal.ofReal m • ((volume.restrict (Ioc a b)).prod ν).map Ψ ≤
      (canonicalArea Γ C).restrict (Ψ₀ '' S) := by
    have hclip : Ψ =ᵐ[volume.restrict S] Ψ₀ := by
      filter_upwards [ae_restrict_mem hS] with p hp
      change Ψ₀ (clamp a b p.1, p.2) = Ψ₀ p
      rw [clamp_eq ⟨hp.1.1.le, hp.1.2⟩]
    rw [hprod, Measure.map_congr hclip]
    exact fermi_graph_tube_area_lower_bound Γ C hInv hc base A hell g hg hS
      (hC.trans' (image_mono (prod_mono Ioc_subset_Icc_self Subset.rfl))) hinj hm
  have hunit (t : ℝ) (ht : t ∈ T) : LipschitzWith 1 (fun s => Ψ (s, t)) := by
    have hab := ha.le.trans hb.le
    have hz (s : ℝ) : fermiGraphTube A ell g (clamp a b s, t) ∈ C :=
      hC (mem_image_of_mem _ ⟨clamp_mem hab s, ht⟩)
    apply LipschitzWith.of_dist_le_mul
    intro s s'
    simp only [NNReal.coe_one, one_mul]
    calc
      _ ≤ dist (fermiGraphTube A ell g (clamp a b s, t))
          (fermiGraphTube A ell g (clamp a b s', t)) := by
        change dist (projection Γ C base (fermiGraphTube A ell g (clamp a b s, t))).val
          (projection Γ C base (fermiGraphTube A ell g (clamp a b s', t))).val ≤ _
        rw [projection_val_of_mem Γ C base _ (hz s), projection_val_of_mem Γ C base _ (hz s')]
        exact OrbitSurface.dist_projection_le Γ _ _
      _ = dist (clamp a b s) (clamp a b s') := by
        unfold fermiGraphTube
        rw [dist_smul, (fermiPoint_isometry_normal (ell * t)).dist_eq, dist_add_right]
      _ ≤ dist s s' := by simpa using (clamp_lipschitz a b).dist_le_mul s s'
  have hL (t : ℝ) (ht : t ∈ T) (r : ℝ) (hr : r ∈ Ioo a 0) : Ψ (r, t) ∉ D := by
    dsimp [Ψ]
    rw [clamp_eq ⟨hr.1.le, hr.2.le.trans hb.le⟩]
    exact hleft t ht r hr
  have hR (t : ℝ) (ht : t ∈ T) (r : ℝ) (hr : r ∈ Ioo 0 b) : Ψ (r, t) ∈ D := by
    dsimp [Ψ]
    rw [clamp_eq ⟨ha.le.trans hr.1.le, hr.2.le⟩]
    exact hright t ht r hr
  exact ⟨Ψ, hΨ, harea, hunit, hL, hR⟩

/-- A curved graph strip inside the actual bordered surface contributes at
least the transverse measure times its lower density. Only its internal
side labels enter the relative relaxed perimeter. -/
theorem fermi_graph_transverse_length_le_relaxed_perimeter
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (base : C)
    (A : SL(2, ℝ)) {ell : ℝ} (hell : 0 < ell)
    (g : ℝ → ℝ) (hg : Continuous g) {a b t₀ t₁ : ℝ} (ha : a < 0) (hb : 0 < b)
    (hC : fermiGraphTube A ell g '' (Icc a b ×ˢ Ioc t₀ t₁) ⊆ C)
    (hinj : InjOn (OrbitSurface.projection Γ ∘ fermiGraphTube A ell g)
      (Ioc a b ×ˢ Ioc t₀ t₁))
    {D : Set (Space Γ C)} (hD : MeasurableSet D) (hfin : canonicalArea Γ C D ≠ ⊤)
    (hleft : ∀ t ∈ Ioc t₀ t₁, ∀ r ∈ Ioo a 0,
      projection Γ C base (fermiGraphTube A ell g (r, t)) ∉ D)
    (hright : ∀ t ∈ Ioc t₀ t₁, ∀ r ∈ Ioo 0 b,
      projection Γ C base (fermiGraphTube A ell g (r, t)) ∈ D)
    {m : ℝ} (hm : ∀ p ∈ Ioc a b ×ˢ Ioc t₀ t₁, m ≤ ell * Real.cosh (p.1 + g p.2)) :
    ENNReal.ofReal m * ENNReal.ofReal (t₁ - t₀) ≤
      perimeter (canonicalArea Γ C) D hD hfin := by
  obtain ⟨Ψ, hΨ, harea, hunit, hL, hR⟩ :=
    exists_fermi_graph_transverse_tube Γ C hInv hc base A hell g hg ha hb
      measurableSet_Ioc hC hinj hleft hright hm
  let ν := volume.restrict (Ioc t₀ t₁)
  have hν : ν univ = ENNReal.ofReal (t₁ - t₀) :=
    (Measure.restrict_apply_univ _).trans Real.volume_Ioc
  let : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.ofReal_lt_top⟩
  have h := normal_tube_transverse_mass_le_perimeter (canonicalArea Γ C) ν hD hfin hΨ ha hb
    (harea.trans Measure.restrict_le_self) ((ae_restrict_mem measurableSet_Ioc).mono hunit)
    ((ae_restrict_mem measurableSet_Ioc).mono hL) ((ae_restrict_mem measurableSet_Ioc).mono hR)
  rwa [hν] at h

/-- The Hausdorff length of the actual central graph is bounded by its
radial Lipschitz constant and its longitudinal Fermi speed. -/
theorem fermi_graph_hausdorff_length_le_of_set
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (base : C) (A : SL(2, ℝ)) {ell : ℝ} (hell : 0 ≤ ell)
    (g : ℝ → ℝ) {K : ℝ≥0} {B : ℝ} {T : Set ℝ} (hB : 0 ≤ B)
    (hg : LipschitzOnWith K g T)
    (hcosh : ∀ t ∈ T, Real.cosh (g t) ≤ B)
    (hC : ∀ t ∈ T, fermiGraphTube A ell g (0, t) ∈ C) :
    (Measure.hausdorffMeasure 1 : Measure (Space Γ C))
        ((fun t => projection Γ C base (fermiGraphTube A ell g (0, t))) '' T) ≤
      ENNReal.ofReal ((K : ℝ) + ell * B) * volume T := by
  let f := fun t : ℝ => projection Γ C base (fermiGraphTube A ell g (0, t))
  have hcoef : 0 ≤ (K : ℝ) + ell * B := add_nonneg K.coe_nonneg (mul_nonneg hell hB)
  have hLip : LipschitzOnWith (Real.toNNReal ((K : ℝ) + ell * B)) f T := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro s hs t ht
    rw [Real.coe_toNNReal _ hcoef]
    have hrad :
        dist (fermiPoint (g s) (ell * s)) (fermiPoint (g t) (ell * s)) ≤ K * dist s t := by
      rw [(fermiPoint_isometry_normal (ell * s)).dist_eq]
      exact (lipschitzOnWith_iff_dist_le_mul.mp hg) s hs t ht
    have hang :
        dist (fermiPoint (g t) (ell * s)) (fermiPoint (g t) (ell * t)) ≤ ell * B * dist s t := by
      have h := dist_fermiPoint_parallel_le (g t) (ell * s) (ell * t)
      rw [show dist (ell * s) (ell * t) = ell * dist s t by
        simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hell]] at h
      calc
        _ ≤ Real.cosh (g t) * (ell * dist s t) := h
        _ ≤ B * (ell * dist s t) :=
          mul_le_mul_of_nonneg_right (hcosh t ht) (mul_nonneg hell (dist_nonneg : 0 ≤ dist s t))
        _ = _ := by ring
    change dist (projection Γ C base (fermiGraphTube A ell g (0, s))).val
      (projection Γ C base (fermiGraphTube A ell g (0, t))).val ≤ _
    rw [projection_val_of_mem Γ C base _ (hC s hs), projection_val_of_mem Γ C base _ (hC t ht)]
    refine (OrbitSurface.dist_projection_le Γ _ _).trans ?_
    simp only [fermiGraphTube, zero_add, dist_smul]
    calc
      _ ≤ dist (fermiPoint (g s) (ell * s)) (fermiPoint (g t) (ell * s)) +
        dist (fermiPoint (g t) (ell * s)) (fermiPoint (g t) (ell * t)) := dist_triangle _ _ _
      _ ≤ (K : ℝ) * dist s t + ell * B * dist s t := add_le_add hrad hang
      _ = _ := (add_mul _ _ _).symm
  have h := hLip.hausdorffMeasure_image_le (by norm_num : 0 ≤ (1 : ℝ))
  rw [ENNReal.rpow_one, hausdorffMeasure_real] at h
  simpa only [f, ENNReal.ofReal] using h

/-- The Hausdorff length of the actual central graph is bounded by its
radial Lipschitz constant and its longitudinal Fermi speed. -/
theorem fermi_graph_hausdorff_length_le
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (base : C) (A : SL(2, ℝ)) {ell : ℝ} (hell : 0 ≤ ell)
    (g : ℝ → ℝ) {K : ℝ≥0} {t₀ t₁ B : ℝ} (hB : 0 ≤ B)
    (hg : LipschitzOnWith K g (Ioc t₀ t₁))
    (hcosh : ∀ t ∈ Ioc t₀ t₁, Real.cosh (g t) ≤ B)
    (hC : ∀ t ∈ Ioc t₀ t₁, fermiGraphTube A ell g (0, t) ∈ C) :
    (Measure.hausdorffMeasure 1 : Measure (Space Γ C))
        ((fun t => projection Γ C base (fermiGraphTube A ell g (0, t))) '' Ioc t₀ t₁) ≤
      ENNReal.ofReal ((K : ℝ) + ell * B) * ENNReal.ofReal (t₁ - t₀) := by
  simpa only [Real.volume_Ioc] using
    fermi_graph_hausdorff_length_le_of_set Γ C base A hell g hB hg hcosh hC

end WP.Spectral.RelativeGeodesic
