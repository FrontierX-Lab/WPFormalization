import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualRegularLeafOrbit
import Mathlib.Algebra.Field.Periodic

/-! Original loop and arc records obtained by affine normalization of
the actual flow parameters. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
local notation "X" => Space Γ C

/-- A single regular positive flow period gives an original simple
closed loop with its exact physical trace. -/
theorem original_closed_loop_of_regular_orbit_period
    (p : ℝ → OrbitSurface Γ) (hp : Continuous p) (τ : ℝ) (hτ : 0 < τ)
    (hPeriod : Periodic p τ) (hInj : InjOn p (Ico 0 τ)) (hReg : ∀ t, regularOrbitCurveAt Γ p t)
    (K : Set (OrbitSurface Γ)) (hK : p '' Ico 0 τ = K)
    (hKI : K ⊆ interior (imageDomain Γ C)) :
    ∃ f : ClosedLoop X, f.Simple ∧ smoothClosedLoop Γ C f ∧
      f.trace ⊆ relativeInterior Γ C ∧ (Subtype.val : X → OrbitSurface Γ) '' f.trace = K := by
  let q (s : ℝ) := p (τ * s)
  have hQ : Continuous q := hp.comp (continuous_const.mul continuous_id)
  have hP (s : ℝ) : q s ∈ K := by
    obtain ⟨t,ht,he⟩ := hPeriod.exists_mem_Ico₀ hτ (τ*s)
    have H : p t ∈ K := hK ▸ mem_image_of_mem p ht
    change p (τ * s) ∈ K
    rwa [he]
  let f : ClosedLoop X := {
    map := ⟨fun t => ⟨q t.val,interior_subset (hKI (hP t.val))⟩,
      (hQ.comp continuous_subtype_val).subtype_mk _⟩
    closed := by
      apply Subtype.ext
      change p (τ * 0) = p (τ * 1)
      simpa using (hPeriod 0).symm }
  have hfVal (t : unitInterval) : (f.map t).val = q t.val := rfl
  refine ⟨f,?_,?_,?_,?_⟩
  · intro s hs t ht he
    have hsτ : τ * s.val ∈ Ico 0 τ :=
      ⟨mul_nonneg hτ.le hs.1,by simpa using mul_lt_mul_of_pos_left (show s.val < 1 from hs.2) hτ⟩
    have htτ : τ * t.val ∈ Ico 0 τ :=
      ⟨mul_nonneg hτ.le ht.1,by simpa using mul_lt_mul_of_pos_left (show t.val < 1 from ht.2) hτ⟩
    exact Subtype.ext (mul_left_cancel₀ hτ.ne' (hInj hsτ htτ (congrArg Subtype.val he)))
  · refine ⟨q,?_,fun _ => rfl,?_⟩
    · intro t
      change p (τ * (t+1)) = p (τ * t)
      rw [mul_add,mul_one,hPeriod]
    · intro t
      have H := regularOrbitCurveAt_affine_time p t τ 0 hτ.ne' (hReg (τ*t+0))
      simpa [q] using H
  · rintro _ ⟨t,rfl⟩
    exact hKI (hP t.val)
  · apply Subset.antisymm
    · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
      exact hP t.val
    · intro y hy
      have hy' : y ∈ p '' Ico 0 τ := by rwa [hK]
      obtain ⟨s,hs,he⟩ := hy'
      let t : unitInterval := ⟨s / τ,div_nonneg hs.1 hτ.le, (div_le_iff₀ hτ).mpr (by simpa using hs.2.le)⟩
      refine ⟨f.map t,mem_range_self _,?_⟩
      change p (τ * (s / τ)) = y
      have hc : τ * (s / τ) = s := by field_simp
      simpa only [hc] using he

/-- A regular compact flow interval crossing the two physical boundary
walls gives one original proper arc with its exact physical trace. -/
theorem original_proper_arc_of_regular_orbit_interval
    (p : ℝ → OrbitSurface Γ) (hp : Continuous p) (a b : ℝ) (hab : a < b)
    (hInj : InjOn p (Icc a b)) (hReg : ∀ t ∈ Icc a b, regularOrbitCurveAt Γ p t)
    (hT₀ : orbitCurveTransverseAt Γ C p a) (hT₁ : orbitCurveTransverseAt Γ C p b)
    (hClosed : ∀ t ∈ Icc a b, p t ∈ imageDomain Γ C)
    (hInt : ∀ t ∈ Ioo a b, p t ∈ interior (imageDomain Γ C))
    (hBoundary₀ : p a ∉ interior (imageDomain Γ C)) (hBoundary₁ : p b ∉ interior (imageDomain Γ C)) :
    ∃ A : C(unitInterval, X), smoothProperArc Γ C A ∧
      (Subtype.val : X → OrbitSurface Γ) '' range A = p '' Icc a b := by
  let δ := b - a
  have hδ : 0 < δ := sub_pos.mpr hab
  let B (s : ℝ) := δ * s + a
  have hB : Continuous B := (continuous_const.mul continuous_id).add continuous_const
  have hB₀ : B 0 = a := by simp [B]
  have hB₁ : B 1 = b := by simp [B,δ]
  have hBC (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : B s ∈ Icc a b := by
    have hL := mul_nonneg hδ.le hs.1
    have hR := mul_le_mul_of_nonneg_left hs.2 hδ.le
    dsimp [B,δ] at *
    constructor <;> linarith
  have hBI (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : B s ∈ Ioo a b := by
    have hL := mul_pos hδ hs.1
    have hR := mul_lt_mul_of_pos_left hs.2 hδ
    dsimp [B,δ] at *
    constructor <;> linarith
  let A : C(unitInterval, X) := ⟨fun s => ⟨p (B s.val),hClosed _ (hBC _ s.property)⟩,
    ((hp.comp hB).comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨A,⟨?_,?_,?_,?_,p ∘ B,fun _ => rfl,?_,?_,?_⟩,?_⟩
  · intro s t he
    have h := hInj (hBC _ s.property) (hBC _ t.property) (congrArg Subtype.val he)
    change δ * s.val + a = δ * t.val + a at h
    exact Subtype.ext (mul_left_cancel₀ hδ.ne' (add_right_cancel h))
  · change p (B 0) ∉ interior (imageDomain Γ C)
    rw [hB₀]
    exact hBoundary₀
  · change p (B 1) ∉ interior (imageDomain Γ C)
    rw [hB₁]
    exact hBoundary₁
  · intro s hs
    exact hInt (B s.val) (hBI s.val hs)
  · intro s hs
    exact regularOrbitCurveAt_affine_time p s δ a hδ.ne' (hReg (B s) (hBC s hs))
  · apply orbitCurveTransverseAt_affine_time p 0 δ a hδ.ne'
    change orbitCurveTransverseAt Γ C p (B 0)
    rwa [hB₀]
  · apply orbitCurveTransverseAt_affine_time p 1 δ a hδ.ne'
    change orbitCurveTransverseAt Γ C p (B 1)
    rwa [hB₁]
  · apply Subset.antisymm
    · rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
      exact mem_image_of_mem p (hBC _ s.property)
    · rintro _ ⟨s,hs,rfl⟩
      let t : unitInterval := ⟨(s - a) / δ,div_nonneg (sub_nonneg.mpr hs.1) hδ.le,
        (div_le_iff₀ hδ).mpr (by dsimp [δ]; linarith [hs.2])⟩
      have hBts : B t.val = s := by
        change δ * ((s-a) / δ) + a = s
        field_simp
        ring
      exact ⟨A t,mem_range_self _,congrArg p hBts⟩

end WP.Spectral.RelativeGeodesic
