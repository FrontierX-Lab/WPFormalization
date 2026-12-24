import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelExteriorDistance
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelDirichletTrace
import Papers.WP.Proof.Spectral.Funnel.Energy.NativeFunnelTail
import Papers.WP.Proof.Spectral.CriticalMatching.MovingArea.FiniteActualIntegrals

/-! The Fourier estimates in (K.13) and (K.14) on the same outward cell of
an actual normalized ground state. The metric tail is read on the quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace WP.V5.Spectral.FunnelModes

open Set Metric MeasureTheory Filter
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.External WP.External.HyperbolicPacking
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.NativeCoreFrontierProof
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.MovingArea
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial Axial.Classification ConvexDomain
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- The outward Fermi coordinate is exactly the distance to the actual
convex core in the surface metric. The axis lies on the original core. -/
theorem exterior_fermi_radial_eq_quotient_infDist_core
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
    (z : ℍ) (hz : 0 < (axialFermiChart (γ : SL(2, ℝ)) hγ z).1) :
    infDist (OrbitSurface.projection Γ z) (imageDomain Γ C) =
      (axialFermiChart (γ : SL(2, ℝ)) hγ z).1 := by
  have hC : (imageDomain Γ C).Nonempty := ⟨_, o, interior_subset ho, rfl⟩
  apply le_antisymm
  · rw [← abs_of_pos hz, ← actual_upstairs_distance_Fermi]
    refine (le_infDist (range_nonempty _)).2 ?_
    intro y hy
    have hyC : y ∈ C := hc.frontier_subset (hAxis hy)
    exact (infDist_le_dist_of_mem (show OrbitSurface.projection Γ y ∈ imageDomain Γ C from
      ⟨y,hyC,rfl⟩)).trans (OrbitSurface.dist_projection_le Γ z y)
  · refine (le_infDist hC).2 ?_
    rintro _ ⟨x,hx,rfl⟩
    exact exterior_fermi_radial_le_quotient_distance_to_core Γ C hconv hInv o ho γ hγ hAxis hSide z x hz hx

/-- Every strictly positive closed metric tail agrees with the corresponding
closed Fermi period, including its lower radial boundary. -/
theorem exterior_fermi_closed_tail_eq_core_distance
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
    (hCover : (imageDomain Γ C)ᶜ ⊆ OrbitSurface.projection Γ ''
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (R : ℝ) (hR : 0 < R) :
    OrbitSurface.projection Γ '' ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm ''
      (Ici R ×ˢ Ico (0 : ℝ) 1)) = {p | R ≤ infDist p (imageDomain Γ C)} := by
  let e := axialFermiChart (γ : SL(2, ℝ)) hγ
  have hEq (p : ℝ × ℝ) (hp : 0 < p.1) :
      infDist (OrbitSurface.projection Γ (e.symm p)) (imageDomain Γ C) = p.1 := by
    have h := exterior_fermi_radial_eq_quotient_infDist_core Γ C hc hconv hInv o ho γ hγ
      hAxis hSide (e.symm p) (by change 0 < (e (e.symm p)).1; simpa only [Homeomorph.apply_symm_apply] using hp)
    change _ = (e (e.symm p)).1 at h
    simpa only [Homeomorph.apply_symm_apply] using h
  ext q
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    change R ≤ infDist (OrbitSurface.projection Γ (e.symm p)) (imageDomain Γ C)
    rw [hEq p (hR.trans_le hp.1)]
    exact hp.1
  · intro hq
    have hn : q ∉ imageDomain Γ C := fun hm => hR.not_ge (hq.trans_eq (infDist_zero_of_mem hm))
    obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hCover hn
    refine ⟨e.symm p,⟨p,⟨?_,hp.2⟩,rfl⟩,rfl⟩
    change R ≤ infDist (OrbitSurface.projection Γ (e.symm p)) (imageDomain Γ C) at hq
    rwa [hEq p hp.1] at hq

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

/-- Equations (K.13)–(K.14) on a single ground state of the literal model,
with its actual outward orientation, exact physical cuff period, phases,
and the summed derivative estimate. -/
theorem actual_model_ground_outward_K13_K14 (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let β := actualFunnelEnergy F s
    let k := Real.sqrt (1 / 4 - β)
    let C := CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group
    ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
      (c : Classes.Primitive Γ) (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|),
      ‖hu.1.2.toLp u‖ = 1 ∧
      hu.1.2.toLp u ∈ PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
      (∀ p, (u p).im = 0 ∧ 0 < (u p).re) ∧
      translationLength (γ : SL(2, ℝ)) = s.val ∧
      OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) = Classes.trace Γ c ∧
      Classes.trace Γ c = frontier (imageDomain Γ C) ∧
      let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s.val
      let b (m : ℤ) := fun r => Real.sqrt (s.val * Real.cosh r) • actualRadialCoefficient v m r
      (∀ m r, -deriv (deriv (b m)) r +
        (k ^ 2 + (1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s.val ^ 2) / Real.cosh r ^ 2) • b m r = 0) ∧
      (∀ m : ℤ, IntegrableOn (fun r => ‖b m r‖ ^ 2) (Ioi 0) ∧
        IntegrableOn (fun r => ‖deriv (b m) r‖ ^ 2) (Ioi 0) ∧
        (∀ r ≥ 0, ∀ t ≥ 0, ‖b m (r+t)‖ ≤ Real.exp (-k*t) * ‖b m r‖) ∧
        (∀ r ≥ 0, b m r = 0 → ∀ t ≥ 0, b m t = 0) ∧
        (∀ r ≥ 0, b m r ≠ 0 → ∀ t ≥ r, 0 < (b m t / b m r).re ∧ (b m t / b m r).im = 0) ∧
        Tendsto (b m) atTop (𝓝 0)) ∧
      (∀ R ≥ 0, (∫ z in {z | R ≤ infDist z (imageDomain Γ C)},
        ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) ≤ Real.exp (-2*k*R)) ∧
      ∀ R l : ℝ, 0 < l → l ≤ R →
        Summable (fun m : ℤ => ∫ r in Ici R, ‖deriv (b m) r‖ ^ 2) ∧
        (∑' m : ℤ, ∫ r in Ici R, ‖deriv (b m) r‖ ^ 2) ≤
          l⁻¹ ^ 2 * Real.exp (-2*k*(R-l)) := by
  dsimp only
  let Γ := actualFunnelGroup s
  let := F.discrete s
  let := F.free s
  let β := actualFunnelEnergy F s
  let k := Real.sqrt (1 / 4 - β)
  let Λ := sourceParabolicAtWaist s.val s.property
  let C := CoreCover.coreDomain Λ.val.group
  obtain ⟨u,hu,c,γ,hγ,hnorm,hEig,hPos,hLen,hProj,hTrace,hInj,hCover,o,ho,hSide⟩ :=
    actual_model_ground_funnel_geometry D M N F hs s
  have hGap : β < 1/4 := (actual_funnel_energy_bounds F s).2
  have hk : 0 < k := Real.sqrt_pos.2 (sub_pos.mpr hGap)
  have hkβ : 1/4-k^2 = β := by
    dsimp only [k]
    rw [Real.sq_sqrt (sub_nonneg.mpr hGap.le)]
    ring
  have hu' : ActualPDE.IsEigenSection Γ (1/4-k^2) u := hkβ.symm ▸ hu
  have hMass : (∫ z, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) = 1 := by
    rw [← norm_toLp_sq_eq_integral _ _ hu.1.2, hnorm, one_pow]
  have hInv := WP.V5.Spectral.NativeCorePI1Proof.lift_core_invariant Λ (literalWaistLift s)
  have hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C := by
    rw [← preimage_frontier Γ C hInv]
    intro x hx
    exact (hProj.trans hTrace) ▸ mem_image_of_mem _ hx
  refine ⟨u,hu,c,γ,hγ,hnorm,hEig,hPos,hLen,hProj,hTrace,?_,?_,?_,?_⟩
  · intro m r
    have h := actual_eigenfunction_mode_K13 Γ u k hu' γ hγ m r
    simpa only [hLen] using h
  · intro m
    obtain ⟨hm,hderiv,hdec⟩ := actual_eigenfunction_mode_halfLine_of_injective_cell Γ u k hk hu' γ hγ m 0 hInj
    obtain ⟨hphase,hzero⟩ := actual_funnel_mode_normalized_positive Γ u β hGap hu γ hγ 0 hInj m
    rw [hLen] at hm hderiv hdec hphase hzero
    refine ⟨hm,hderiv,hdec,?_,hphase,hzero⟩
    intro r hr hz t ht
    let a (x : ℝ) := Real.sqrt (s.val * Real.cosh x) • actualRadialCoefficient
      (complexConjugatedFermiPullback Γ u (conjugator γ hγ) s.val) m x
    change a r = 0 at hz
    change a t = 0
    by_cases htr : t ≤ r
    · by_contra hne
      have hh := (hphase t ht hne r htr).1
      change 0 < (a r / a t).re at hh
      rw [hz,zero_div,Complex.zero_re] at hh
      exact (lt_irrefl 0) hh
    · have h := hdec r hr (t-r) (by linarith)
      change ‖a (r+(t-r))‖ ≤ Real.exp (-k*(t-r))*‖a r‖ at h
      rw [show r + (t-r) = t by ring, hz, norm_zero, mul_zero] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  · intro R hR
    rcases eq_or_lt_of_le hR with rfl | hR'
    · change (∫ z in {z | (0:ℝ) ≤ infDist z (imageDomain Γ C)},
          ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) ≤ Real.exp (-2*k*0)
      rw [show {z | (0:ℝ) ≤ infDist z (imageDomain Γ C)} = univ by simp [infDist_nonneg],
        Measure.restrict_univ,hMass,mul_zero,Real.exp_zero]
    · have hm := actual_funnel_halfLine_mass_decay_of_injective_cell Γ u k hk hu' γ hγ 0 R hR hInj
      dsimp only at hm
      rw [zero_add,hMass,mul_one] at hm
      rw [← Measure.restrict_congr_set (actual_fermi_closed_tail_ae_eq Γ γ hγ R),
        exterior_fermi_closed_tail_eq_core_distance Γ C (CoreCover.coreDomain_closed _)
          (CoreCover.coreDomain_convex _) hInv o ho γ hγ hAxis hSide hCover R hR'] at hm
      exact hm
  · intro R l hl hR
    have hm := actual_funnel_halfLine_derivative_decay_of_injective_cell Γ u k hk hu' γ hγ R l hl hR hInj
    simpa only [hLen,hMass,mul_one] using hm

end WP.V5.Spectral.FunnelModes
