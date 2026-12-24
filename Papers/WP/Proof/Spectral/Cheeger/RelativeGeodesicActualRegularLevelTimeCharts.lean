import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualLevelTrajectoryGerms

/-! The original level inherits relative trajectory neighborhoods at every time. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff UpperHalfPlane MatrixGroups Manifold

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Compact-level trajectories have actual open neighborhoods in their relative
time branches. The exact physical interior identifies precisely the two-sided times. -/
theorem actualRegularLevelTimeCharts
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hConv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (hGeo : LocallyGeodesicBoundary C)
    (u : Space Γ C → ℝ) (φ : ℂ → ℝ) (r : ℝ) (hReg : RegularRelativeLevel C φ r)
    (hRead : ∀ w : C, φ (w.val : ℂ) = u (restrictedProjection Γ C w))
    (F : OrbitSurface Γ → ℝ) (W : Set (OrbitSurface Γ))
    (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ F) (hW : IsOpen W)
    (hKW : (Subtype.val '' {x : Space Γ C | u x = r}) ⊆ W)
    (hFW : ∀ x : Space Γ C, x.val ∈ W → F x = u x)
    (hD : ∀ z : C, OrbitSurface.projection Γ z.val ∈ W →
      fderiv ℝ (F ∘ originalComplexOrbitProjection Γ) (z.val : ℂ) =
        fderiv ℝ φ (z.val : ℂ))
    (V : (q : OrbitSurface Γ) → TangentSpace 𝓘(ℝ, ℂ) q)
    (hV : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, ℂ) (OrbitSurface Γ))))
    (hVN : ∀ x : Space Γ C, u x = r → V x.val ≠ 0)
    (A : AddAction ℝ (OrbitSurface Γ))
    (hA : ∀ x : OrbitSurface Γ, IsMIntegralCurve (fun t : ℝ => A.vadd t x) V)
    (hCons : ∀ x : OrbitSurface Γ, ∀ t : ℝ, F (A.vadd t x) = F x) :
    let K := Subtype.val '' {x : Space Γ C | u x = r}
    let := A
    (∀ y : K, ∀ B : Set ℝ, IsOpen B → (0 : ℝ) ∈ B →
      flowTimeComponentMap K y.val '' ((Subtype.val : flowTimeComponent K y.val → ℝ) ⁻¹' B) ∈ 𝓝 y) ∧
    (∀ x : OrbitSurface Γ, ∀ t : ℝ, A.vadd t x ∈ K →
      (A.vadd t x ∈ interior (imageDomain Γ C) ↔ ∀ᶠ s in 𝓝 t, A.vadd s x ∈ K) ∧
      (A.vadd t x ∉ interior (imageDomain Γ C) →
        orbitCurveTransverseAt Γ C (fun s => A.vadd s x) t) ∧
      regularOrbitCurveAt Γ (fun s => A.vadd s x) t) ∧
    (∀ y : K, ∃ (e : OpenPartialHomeomorph (OrbitSurface Γ) (ℝ × ℝ)) (J : Set ℝ),
      y.val ∈ e.source ∧ (J = univ ∨ J = Iic 0) ∧
      ∀ z ∈ e.source, z ∈ K ↔ (e z).1 = r ∧ (e z).2 ∈ J) := by
  let K := Subtype.val '' {x : Space Γ C | u x = r}
  let := A
  let : IsManifold 𝓘(ℝ, ℂ) ∞ (OrbitSurface Γ) := IsManifold.of_le (show ∞ ≤ ω from le_top)
  have hFq (x : OrbitSurface Γ) (hx : x ∈ K) : F x = r := by
    obtain ⟨q, hq, rfl⟩ := hx
    exact (hFW q (hKW ⟨q, hq, rfl⟩)).trans hq
  have hKq (x : OrbitSurface Γ) (hx : x ∈ W) :
      x ∈ K ↔ F x = r ∧ x ∈ imageDomain Γ C := by
    constructor
    · intro hxK
      obtain ⟨q, hq, rfl⟩ := hxK
      exact ⟨hFq _ ⟨q, hq, rfl⟩, q.property⟩
    · rintro ⟨hEq, hC⟩
      exact ⟨⟨x, hC⟩, (hFW ⟨x, hC⟩ hx).symm.trans hEq, rfl⟩
  have hTraj (x : OrbitSurface Γ) (t : ℝ) (ht : A.vadd t x ∈ K) :
      ∃ (e : OpenPartialHomeomorph (OrbitSurface Γ) (ℝ × ℝ)) (J : Set ℝ),
        OrdConnected J ∧ (J = univ ∨ J = Iic 0) ∧ A.vadd t x ∈ e.source ∧
        (∀ q ∈ e.source, q ∈ K ↔ (e q).1 = r ∧ (e q).2 ∈ J) ∧
        ((fun s => (e (A.vadd s x)).1) =ᶠ[𝓝 t] fun _ => r) ∧
        ContDiffAt ℝ ∞ (fun s => (e (A.vadd s x)).2) t ∧
        deriv (fun s => (e (A.vadd s x)).2) t ≠ 0 ∧
        (A.vadd t x ∈ interior (imageDomain Γ C) ↔ ∀ᶠ s in 𝓝 t, A.vadd s x ∈ K) ∧
        (A.vadd t x ∉ interior (imageDomain Γ C) →
          orbitCurveTransverseAt Γ C (fun s => A.vadd s x) t) ∧
        regularOrbitCurveAt Γ (fun s => A.vadd s x) t := by
    let p (s : ℝ) := A.vadd s x
    obtain ⟨q, hq, hqp⟩ := ht
    have hpt : p t ∈ K := ⟨q, hq, hqp⟩
    obtain ⟨z, hz, hzq⟩ := q.property
    have hPz : OrbitSurface.projection Γ z = p t := hzq.trans hqp
    have hpW : p t ∈ W := hKW hpt
    have hzW : OrbitSurface.projection Γ z ∈ W := hPz.symm ▸ hpW
    have hEq : restrictedProjection Γ C ⟨z, hz⟩ = q := Subtype.ext hzq
    have hzφ : φ (z : ℂ) = r := (hRead ⟨z, hz⟩).trans (hEq.symm ▸ hq)
    obtain ⟨c⟩ := exists_ambientLevelKleinChart Γ C hc hConv o ho hGeo u φ r hReg hRead
      F W hF hW hFW z hz hzW hzφ (hD ⟨z, hz⟩ hzW)
    have hpS : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ p t :=
      contMDiff_manifold_integral_curve_of_smooth (hA x) hV t
    have hpV : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) p t) (1 : ℝ) ≠ 0 := by
      rw [manifold_integral_curve_velocity (hA x) t, ← hqp]
      exact hVN q hq
    have hpF (s : ℝ) : F (p s) = r :=
      (hCons x s).trans ((hCons x t).symm.trans (hFq _ hpt))
    obtain ⟨e, he, heRead, heF, heS, heV, heI, heT⟩ :=
      actualLevelTrajectoryGerms Γ hInv hW z hz t r hPz hpW hpS hpV
        (Eventually.of_forall hpF) c
    have hChart (w : OrbitSurface Γ) (hw : w ∈ e.source) :
        w ∈ K ↔ (e w).1 = r ∧ (e w).2 ∈ c.second_set := by
      obtain ⟨hwW, hwF, hwS⟩ := heRead w hw
      rw [hwF, ← hwS, hKq w hwW]
    have hNear : (∀ᶠ s in 𝓝 t, p s ∈ K) ↔ ∀ᶠ s in 𝓝 t, p s ∈ imageDomain Γ C := by
      constructor
      · intro hN
        filter_upwards [hN] with s hs
        obtain ⟨q', _, hq'⟩ := hs
        exact hq' ▸ q'.property
      · intro hN
        filter_upwards [hN, hpS.continuousAt (e.open_source.mem_nhds he)] with s hs hsE
        exact (hKq (p s) (heRead _ hsE).1).mpr ⟨hpF s, hs⟩
    have hKind : c.second_set = univ ∨ c.second_set = Iic 0 :=
      c.interior_or_boundary.imp And.right (fun h => h.2.1)
    exact ⟨e, c.second_set, c.second_ordConnected, hKind, he, hChart, heF, heS, heV,
      heI.trans hNear.symm, heT, regularOrbitCurveAt_of_manifold_velocity p t hpS hpV⟩
  have hZero (y : K) : A.vadd 0 y.val ∈ K := by
    change (0 : ℝ) +ᵥ y.val ∈ K
    rw [zero_vadd]
    exact y.property
  refine ⟨?_, ?_, ?_⟩
  · intro y B hB h0
    obtain ⟨e, J, hJ, _, he, hChart, heF, heS, heV, _, _, _⟩ := hTraj y.val 0 (hZero y)
    have hy : y.val ∈ e.source := (A.zero_vadd y.val) ▸ he
    let : OrdConnected J := hJ
    have hCont := (hA y.val).continuous.continuousAt (x := (0 : ℝ))
    exact flowTimeComponentMap_near_zero_of_level_chart K y e hy r J hChart
      hCont heF (heS.of_le (by simp)) heV B hB h0
  · intro x t ht
    obtain ⟨_, _, _, _, _, _, _, _, _, hI, hT, hR⟩ := hTraj x t ht
    exact ⟨hI, hT, hR⟩
  · intro y
    obtain ⟨e, J, _, hJ, he, hChart, _, _, _, _, _, _⟩ := hTraj y.val 0 (hZero y)
    exact ⟨e, J, (A.zero_vadd y.val) ▸ he, hJ, hChart⟩

end WP.Spectral.RelativeGeodesic
