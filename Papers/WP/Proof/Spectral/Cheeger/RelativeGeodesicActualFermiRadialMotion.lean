import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiCylinder
import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothFermiGerm
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Radial motion on the original embedded Fermi cylinder. -/

noncomputable section
set_option autoImplicit false

open Filter Set Topology
open scoped ContDiff Manifold MatrixGroups Topology UpperHalfPlane
open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- Conjugate a smooth radial isotopy in the actual collar. Its support is
contained in the image of the prescribed radii, with the physical longitudinal
coordinate retained on each original lifted track. -/
theorem exists_actual_fermi_radial_motion
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (lift : C(unitInterval, ℍ)) (hlift : ∀ t, OrbitSurface.projection Γ (lift t) = f.map t)
    (γ : Γ) (hEnd : lift 1 = (γ : SL(2, ℝ)) • lift 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (ρ : ℝ) (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (S : Set ℝ) (hS : IsCompact S) (hSρ : S ⊆ {r : ℝ | |r| < ρ})
    (hInside : ∀ r ∈ S, ∀ s : ℝ,
      OrbitSurface.projection Γ (conjugator γ hγ • fermiPoint r s) ∈ interior (imageDomain Γ C))
    (F : ℝ → ℝ ≃ₜ ℝ) (hFzero : F 0 = Homeomorph.refl ℝ)
    (hFSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2))
    (hFInv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) ((F t).symm : ℝ → ℝ))
    (hFout : ∀ t r, r ∉ S → F t r = r) :
    ∃ M : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ actualFermiCylinder Γ γ hγ '' (S ×ˢ univ) → M.map t x = x) ∧
      ∀ (t r s : ℝ), |r| < ρ →
        M.map t (OrbitSurface.projection Γ (conjugator γ hγ • fermiPoint r s)) =
          OrbitSurface.projection Γ (conjugator γ hγ • fermiPoint (F t r) s) := by
  classical
  let ell := translationLength (γ : SL(2, ℝ))
  let A := conjugator γ hγ
  let Q (p : ℝ × ℝ) : ℍ := A • fermiPoint p.1 p.2
  let Ψ (p : ℝ × ℝ) : OrbitSurface Γ := OrbitSurface.projection Γ (Q p)
  let Z := {p : ℝ × AddCircle ell | |p.1| < ρ}
  let cyl := actualFermiCylinder Γ γ hγ
  let j (z : Z) : OrbitSurface Γ := cyl z.val
  have hJ : IsOpenEmbedding j := actualFermiCylinder_isOpenEmbedding Γ f hf lift hlift γ hEnd hγ ρ hρ
  let E := hJ.isEmbedding.toHomeomorph
  let K : Set (OrbitSurface Γ) := cyl '' (S ×ˢ (univ : Set (AddCircle ell)))
  let : Fact (0 < ell) := ⟨translationLength_pos γ hγ⟩
  have hK : IsCompact K := (hS.prod isCompact_univ).image cyl.continuous
  have hKRange : K ⊆ range j := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hSρ hz.1⟩, rfl⟩
  have hKInside : K ⊆ interior (imageDomain Γ C) := by
    rintro _ ⟨⟨r, θ⟩, hr, rfl⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [show cyl (r, (s : AddCircle ell)) = Ψ (r, s) from actualFermiCylinder_apply Γ γ hγ r s]
    exact hInside r hr.1 s
  have hMap (r s : ℝ) (hr : |r| < ρ) :
      Ψ (r, s) = j ⟨(r, (s : AddCircle ell)), hr⟩ :=
    (actualFermiCylinder_apply Γ γ hγ r s).symm
  have hFmem (t r : ℝ) : |F t r| < ρ ↔ |r| < ρ := by
    constructor
    · intro hr
      by_contra hn
      rw [hFout t r (fun hs => hn (hSρ hs))] at hr
      exact hn hr
    · intro hr
      by_contra hn
      have he : F t r = r := (F t).injective (hFout t (F t r) (fun hs => hn (hSρ hs)))
      exact hn (he.symm ▸ hr)
  have hGmem (t r : ℝ) (hr : |r| < ρ) : |(F t).symm r| < ρ := by
    apply (hFmem t ((F t).symm r)).mp
    simpa only [Homeomorph.apply_symm_apply] using hr
  let fZ (t : ℝ) (z : Z) : Z := ⟨(F t z.val.1, z.val.2), (hFmem t _).mpr z.property⟩
  let gZ (t : ℝ) (z : Z) : Z := ⟨((F t).symm z.val.1, z.val.2), hGmem t _ z.property⟩
  have hGf (t : ℝ) (z : Z) : gZ t (fZ t z) = z :=
    Subtype.ext (Prod.ext ((F t).symm_apply_apply _) rfl)
  have hFg (t : ℝ) (z : Z) : fZ t (gZ t z) = z :=
    Subtype.ext (Prod.ext ((F t).apply_symm_apply _) rfl)
  let go (t : ℝ) (x : OrbitSurface Γ) :=
    if hx : x ∈ range j then j (fZ t (E.symm ⟨x, hx⟩)) else x
  let back (t : ℝ) (x : OrbitSurface Γ) :=
    if hx : x ∈ range j then j (gZ t (E.symm ⟨x, hx⟩)) else x
  have hGo (t : ℝ) (z : Z) : go t (j z) = j (fZ t z) := by
    have hz : j z ∈ range j := ⟨z, rfl⟩
    dsimp only [go]
    rw [dite_eq_left hz]
    exact congrArg (fun v : Z => j (fZ t v)) (E.symm_apply_apply z)
  have hBack (t : ℝ) (z : Z) : back t (j z) = j (gZ t z) := by
    have hz : j z ∈ range j := ⟨z, rfl⟩
    dsimp only [back]
    rw [dite_eq_left hz]
    exact congrArg (fun v : Z => j (gZ t v)) (E.symm_apply_apply z)
  have hLeft (t : ℝ) : Function.LeftInverse (back t) (go t) := by
    intro x
    by_cases hx : x ∈ range j
    · obtain ⟨z, rfl⟩ := hx
      rw [hGo, hBack, hGf]
    · simp only [go, back, dite_eq_right hx]
  have hRight (t : ℝ) : Function.RightInverse (back t) (go t) := by
    intro x
    by_cases hx : x ∈ range j
    · obtain ⟨z, rfl⟩ := hx
      rw [hBack, hGo, hFg]
    · simp only [go, back, dite_eq_right hx]
  have hFix (t : ℝ) (x : OrbitSurface Γ) (hx : x ∉ K) : go t x = x := by
    by_cases hxJ : x ∈ range j
    · obtain ⟨z, rfl⟩ := hxJ
      have hz : z.val.1 ∉ S := fun h => hx ⟨z.val, ⟨h, mem_univ _⟩, rfl⟩
      rw [hGo t z, show fZ t z = z from Subtype.ext (Prod.ext (hFout t _ hz) rfl)]
    · exact dite_eq_right hxJ
  have hFixInv (t : ℝ) (x : OrbitSurface Γ) (hx : x ∉ K) : back t x = x :=
    (congrArg (back t) (hFix t x hx)).symm.trans (hLeft t x)
  obtain ⟨χ, hχ, hχSmooth⟩ := actual_fermi_lift_smooth_inverse A 1 one_ne_zero
  have hχLeft (p : ℝ × ℝ) : χ (Q p : ℂ) = p := by
    simpa only [Q, one_mul] using hχ p
  have hχRight (z : ℍ) : Q (χ (z : ℂ)) = z := by
    let p := fermiCoordinates (A⁻¹ • z)
    have hp : Q p = z := by
      dsimp only [Q, p]
      rw [fermiPoint_coordinates, smul_inv_smul]
    calc
      Q (χ (z : ℂ)) = Q (χ (Q p : ℂ)) := congrArg (fun w : ℍ => Q (χ (w : ℂ))) hp.symm
      _ = Q p := congrArg Q (hχLeft p)
      _ = z := hp
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (Q p : ℂ)) := by
    simpa only [Q, one_mul] using contDiff_actual_fermi_lift A 1
  have hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) Ψ := by
    intro p
    have hUpper : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) Q p := by
      have hOf := (real_contMDiffAt_of_complex
        (UpperHalfPlane.contMDiffAt_ofComplex (Q p).im_pos)).of_le
          (show (⊤ : ℕ∞) ≤ ω from le_top)
      have hComp := hOf.comp p hQ.contMDiff.contMDiffAt
      change ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
        (fun v : ℝ × ℝ => UpperHalfPlane.ofComplex (Q v : ℂ)) p at hComp
      simpa only [UpperHalfPlane.ofComplex_apply] using hComp
    exact ((real_contMDiffAt_of_complex (OrbitSurface.analytic_projection Γ (Q p))).of_le
      (show (⊤ : ℕ∞) ≤ ω from le_top)).comp p hUpper
  have hCoordinates (x : OrbitSurface Γ) (hx : x ∈ range j) :
      ∃ u : OrbitSurface Γ → ℝ × ℝ,
        ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) u x ∧
        ∀ᶠ y in 𝓝 x, ∃ hy : |(u y).1| < ρ,
          y = j ⟨((u y).1, ((u y).2 : AddCircle ell)), hy⟩ := by
    obtain ⟨⟨⟨r, θ⟩, hr⟩, hx⟩ := hx
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
    let a : ℍ := Q (r, s)
    have ha : OrbitSurface.projection Γ a = x := (hMap r s hr).trans hx
    let loc := OrbitSurface.localInverse Γ a
    have hAt : a ∈ loc.target :=
      (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target
    have hxLoc : x ∈ loc.source := by
      simpa only [loc, OrbitSurface.localInverse_symm, ha] using loc.map_target hAt
    have hLocx : loc x = a := by
      simpa only [loc, OrbitSurface.localInverse_symm, ha] using loc.right_inv hAt
    let u (y : OrbitSurface Γ) := χ (loc y : ℂ)
    have hLocSmooth := (real_contMDiffAt_of_complex
      (OrbitSurface.analyticAt_localInverse Γ a hxLoc)).of_le (show (⊤ : ℕ∞) ≤ ω from le_top)
    have hCoe := (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe (loc x))).of_le
      (show (⊤ : ℕ∞) ≤ ω from le_top)
    have hu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) u x :=
      (hχSmooth (loc x)).contMDiffAt.comp x (hCoe.comp x hLocSmooth)
    have hux : u x = (r, s) := by
      change χ (loc x : ℂ) = (r, s)
      rw [hLocx]
      exact hχLeft (r, s)
    have hBand : |(u x).1| < ρ := by
      rw [hux]
      exact hr
    have hBandCont : ContinuousAt (fun y => |(u y).1|) x :=
      continuous_abs.continuousAt.comp hu.continuousAt.fst
    refine ⟨u, hu, ?_⟩
    filter_upwards [loc.open_source.mem_nhds hxLoc,
      hBandCont (isOpen_Iio.mem_nhds hBand)] with y hyLoc hy
    have hpy : OrbitSurface.projection Γ (loc y) = y := by
      simpa only [loc, OrbitSurface.localInverse_symm] using loc.left_inv hyLoc
    have hRecover : Ψ (u y) = y := by
      change OrbitSurface.projection Γ (Q (χ (loc y : ℂ))) = y
      rw [hχRight, hpy]
    refine ⟨hy, hRecover.symm.trans ?_⟩
    simpa only [Prod.eta] using hMap (u y).1 (u y).2 hy
  have hMCoord : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => (F p.1 p.2.1, p.2.2)) :=
    (hFSmooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_snd)
  have hSmooth : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
      (fun p : ℝ × OrbitSurface Γ => go p.1 p.2) := by
    intro p
    by_cases hp : p.2 ∈ range j
    · obtain ⟨u, hu, hEvent⟩ := hCoordinates p.2 hp
      have hIn : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × (ℝ × ℝ))
          (⊤ : ℕ∞) (fun v : ℝ × OrbitSurface Γ => (v.1, u v.2)) p :=
        contMDiffAt_fst.prodMk_space (hu.comp p contMDiffAt_snd)
      have hLocal := (hΨ (F p.1 (u p.2).1, (u p.2).2)).comp p
        (hMCoord.contMDiff.contMDiffAt.comp p hIn)
      apply hLocal.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt hEvent] with v hv
      obtain ⟨hh, hc⟩ := hv
      change go v.1 v.2 = Ψ (F v.1 (u v.2).1, (u v.2).2)
      have he := congrArg (go v.1) hc
      rw [hGo] at he
      exact he.trans (hMap _ _ ((hFmem v.1 _).mpr hh)).symm
    · have hp' : p.2 ∉ K := fun h => hp (hKRange h)
      apply contMDiffAt_snd.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt (hK.isClosed.isOpen_compl.mem_nhds hp')]
        with v hv
      exact hFix v.1 v.2 hv
  have hSmoothInv (t : ℝ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (back t) := by
    intro x
    by_cases hx : x ∈ range j
    · obtain ⟨u, hu, hEvent⟩ := hCoordinates x hx
      have hInvCoord : ContDiff ℝ (⊤ : ℕ∞)
          (fun v : ℝ × ℝ => ((F t).symm v.1, v.2)) :=
        ((hFInv t).comp contDiff_fst).prodMk contDiff_snd
      have hLocal := (hΨ ((F t).symm (u x).1, (u x).2)).comp x
        (hInvCoord.contMDiff.contMDiffAt.comp x hu)
      apply hLocal.congr_of_eventuallyEq
      filter_upwards [hEvent] with y hy
      obtain ⟨hh, hc⟩ := hy
      change back t y = Ψ ((F t).symm (u y).1, (u y).2)
      have he := congrArg (back t) hc
      rw [hBack] at he
      exact he.trans (hMap _ _ (hGmem t _ hh)).symm
    · have hx' : x ∉ K := fun h => hx (hKRange h)
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx'] with y hy
      exact hFixInv t y hy
  let Mmap (t : ℝ) : OrbitSurface Γ ≃ₜ OrbitSurface Γ :=
    { toFun := go t
      invFun := back t
      left_inv := hLeft t
      right_inv := hRight t
      continuous_toFun := hSmooth.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := (hSmoothInv t).continuous }
  have hStart : Mmap 0 = Homeomorph.refl _ := by
    ext x
    change go 0 x = x
    by_cases hx : x ∈ range j
    · obtain ⟨z, rfl⟩ := hx
      have hz : fZ 0 z = z := Subtype.ext (Prod.ext (by
        change F 0 z.val.1 = z.val.1
        simp only [hFzero, Homeomorph.refl_apply, id_eq]) rfl)
      rw [hGo, hz]
    · exact dite_eq_right hx
  let M : CompactCutIsotopy Γ C := ⟨Mmap, hStart, hSmooth, hSmoothInv,
    ⟨K, hK, hKInside, hFix⟩⟩
  refine ⟨M, hFix, ?_⟩
  intro t r s hr
  change go t (Ψ (r, s)) = Ψ (F t r, s)
  rw [hMap r s hr, hMap (F t r) s ((hFmem t r).mpr hr), hGo]

end WP.Spectral.RelativeGeodesic
