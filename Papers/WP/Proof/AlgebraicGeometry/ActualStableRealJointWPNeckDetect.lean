import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckContract
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFiniteAnalytic

/-! A transverse zero of a section detects a node obstructed by its tangent. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet Polynomial PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)

open Filter Forget.Fibre StableMarkedFamilyOver
open scoped _root_.Topology
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n d : ℕ} {ι : Type} (Y : ι → StableMarkedFamilyOver k g n) (i : ι)
  [IsAffine (Y i).base] (A : LocalChart (Y i).ground d) {x : Model d}
local notation "F" => StableMarkedFamilyOver.family (Y i)
local notation "p" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y i)))


theorem detects_divisor [LocallyOfFiniteType (Y i).ground] (hx : x ∈ A.domain)
    (hc : ∀ L : StableMarkedCurveFamily D g n, AtlasAt Y Jet.base L)
    {H : Model d → ℂ} (hH : AnalyticAt ℂ H x) (h₀ : H x = 0)
    {w : Model d} (hw : fderiv ℂ H x w ≠ 0)
    (hs : ∀ᶠ z in 𝓝 x, Smooth (pullback.snd p (A.point z)) → H z ≠ 0) :
    ∃ a : Nodes F (A.point x), ¬ liftable F (A.analytic x hx)
      (a.val ≫ SmoothingDensity.inc F) w ∧
      ∃ M : Sheet.ModelAt F (a.val ≫ SmoothingDensity.inc F),
        ∃ u : Model d → ℂ, AnalyticAt ℂ u x ∧ u x ≠ 0 ∧
          ∀ᶠ z in 𝓝 x, H z = M.pair.parameter (A.point z) * u z := by
  let I := Nodes F (A.point x)
  let _ := finite_nodes F (A.point x)
  let _ : IsLocallyNoetherian (Y i).base := LocallyOfFiniteType.isLocallyNoetherian (Y i).ground
  let _ := A.etale
  let hA := A.analytic x hx
  have test (a : I) : ∃ v, ¬ liftable F hA (a.val ≫ SmoothingDensity.inc F) v := by
    obtain ⟨z,hz,hz',hn⟩ := marked_node F (A.point x) a
    obtain ⟨t,ht,hg,hno,-⟩ := SmoothingDensity.independent_tangent Y i (A.point x)
      (A.ground_eq hx) z hz hn hc
    obtain ⟨v,rfl⟩ := Jet.exhaustive hA A.projection
      ((A.isOpen.eventually_mem hx).mono A.section_eq) t ht (by rw [A.base]; exact hg)
    exact ⟨v,hz' ▸ hno⟩
  choose v hv using test
  choose f hf hf₀ hd hU hD hM using fun a : I => modeled_parameter F hA a (v a) (hv a)
  have hne : fderiv ℂ H x ≠ 0 := fun h => hw (by rw [h]; rfl)
  obtain ⟨T,U,z,ht,hu,ht',hu',hi,hz⟩ := Division.rectify hH h₀ hne
  let r (y : Model d) := U (T y - H y • z)
  have hr : AnalyticAt ℂ r x := hu.comp_of_eq (ht.sub (hH.smul analyticAt_const))
    (by simp [ht',h₀])
  have hr' : r x = x := by simp [r,ht',h₀,hu']
  have tr : Tendsto r (𝓝 x) (𝓝 x) := by simpa only [hr'] using hr.continuousAt.tendsto
  have hc' : ∀ᶠ y in 𝓝 x, ∃ a : I, f a (r y) = 0 := by
    filter_upwards [hz,tr.eventually hs,tr.eventually (punctured_smooth F hA f hD)]
      with y hy h₁ h₂
    by_contra! h
    exact h₁ (h₂ h) hy
  obtain ⟨a,ha⟩ := finite_analytic (f := fun a => f a ∘ r) (g := fun _ => (0 : ℂ))
    (fun a => (hf a).comp_of_eq hr hr') analyticAt_const hc'
  have h : ∀ᶠ y in 𝓝 x, H y = 0 → f a y = 0 := by
    filter_upwards [ha,hi] with y hy hy' h₁
    simpa only [Function.comp_apply,r,h₁,zero_smul,sub_zero,hy'] using hy
  have hna : fderiv ℂ (f a) x ≠ 0 :=
    fun he => hv a ((hd a (v a)).mp (by rw [he]; rfl))
  obtain ⟨u,hu,hux,hue⟩ := Division.unit (hf a) hH h₀ hne hna h
  obtain ⟨M,hM'⟩ := hM a
  refine ⟨a,?_,M,(fun y => (u y)⁻¹),hu.inv hux,inv_ne_zero hux,?_⟩
  · intro h'
    have he := (hd a w).mpr h'
    rw [Division.derivative hH hu h₀ hue] at he
    exact mul_ne_zero hux hw he
  filter_upwards [hM',hue,hu.continuousAt.eventually_ne hux] with y hy hy' hn
  change M.pair.parameter (A.point y) = f a y at hy
  rw [hy,hy',mul_inv_cancel_right₀ hn]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
