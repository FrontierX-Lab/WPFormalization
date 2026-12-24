import Papers.WP.Proof.Spectral.RegularizedHeatSource.CompactWpHeatL1
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Heat

/-! Gaussian cutoff error for the full heat orbital series on the same WP
source, normalized by the cusp count using the actual Gauss--Bonnet area. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving.Wrappers SimpleHeat WP.V5.Stage1.OrbitalGaussian
open WP.Geometry.HyperbolicModel WP.Geometry.ActualOrientedPrimitive
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal BigOperators

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB)

/-- The actual (uncut) hyperbolic orbital heat sum on the fixed WP source. -/
def actualWpFullHeatOrbital {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (z : ℂ) : ℂ :=
  if hs : WP.Stable g n then
    actualHeatOrbitalTail (sourceLift W g n hs X).group (fun _ => 0) z
  else 0

/-- All positive repetitions on the actual WP surface, with both source
orientations and the printed Selberg denominator. -/
theorem actual_wp_full_heat_orbital_oriented {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (z : ℂ) (hz : 0 < z.re) :
    actualWpFullHeatOrbital W X z =
      ∑' γ : WP.Geometry.ActualOrientedPrimitive.Primitive (sourceLift W g n hs X).group,
        ∑' k : ℕ, orientedRepetition (sourceLift W g n hs X).group (geodesicHeatKernel z) γ k := by
  rw [actualWpFullHeatOrbital,dite_eq_left hs]
  let l := sourceLift W g n hs X
  exact full_oriented_heat_eq_iterated l.group
    (source_lift_finite_area (A.model g n X).surface (hc g n X) l) z hz

/-- The uncut-to-cutoff comparison is pointwise on the original WP source.
The constants are uniform in the surface and locally uniform in time. -/
theorem actual_wp_heat_orbital_gaussian_tail (K : Set ℂ) (hK : IsCompact K)
    (hKre : ∀ z ∈ K, 0 < z.re) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
      (R : ℝ) (hR : 2 ≤ R) (z : ℂ), z ∈ K →
      ‖actualWpFullHeatOrbital W X z - actualWpCompactHeatOrbital W X R hR z‖ ≤
        C * (2 * Real.pi * (2 * (g : ℝ) + (n : ℝ))) * Real.exp (-c * R ^ 2) := by
  obtain ⟨C,c,hC,hc',h⟩ := actual_orbital_heat_gaussian_tail K hK hKre
  refine ⟨C,c,hC,hc',?_⟩
  intro g n X R hR z hz
  by_cases hs : WP.Stable g n
  · let l := sourceLift W g n hs X
    have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
    have ht := h l.group hf R hR (heatCutoff R hR) (heatCutoff_range R hR)
      (heatCutoff_one R hR) z hz
    have hout (s : ℝ) (hs : R+1 < s) : heatCutoff R hR s = 0 := heatCutoff_zero R hR s hs.le
    rw [actualWpFullHeatOrbital,actualWpCompactHeatOrbital,dite_eq_left hs,dite_eq_left hs]
    change ‖actualHeatOrbitalTail l.group (fun _ => 0) z -
      actualCompactHeatOrbital l.group hf (R+1) (heatCutoff R hR) z‖ ≤ _
    rw [heat_orbital_cutoff_identity l.group hf (R+1) (by linarith) (heatCutoff R hR) hout z
      (hKre z hz) ht.1]
    have ha : OrbitSurface.area l.group univ = (A.model g n X).surface.area univ := by
      have hm := (sourceIsometry_area (A.model g n X).surface (hc g n X) l).measure_preimage
        (s := univ) MeasurableSet.univ
      simpa only [preimage_univ] using hm
    have hArea : (OrbitSurface.area l.group univ).toReal ≤
        2 * Real.pi * (2 * (g : ℝ) + (n : ℝ)) := by
      rw [ha,←SB.area_eq_source g n hs X,SB.actualArea g n hs X]
      have hgn : (2 : ℝ) < 2*(g:ℝ)+(n:ℝ) := by exact_mod_cast hs
      have hnonneg : 0 ≤ 2 * (g : ℝ) - 2 + (n : ℝ) := by linarith
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hnonneg)]
      gcongr
      linarith
    exact ht.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hArea hC.le) (by positivity))
  · rw [actualWpFullHeatOrbital,actualWpCompactHeatOrbital,dite_eq_right hs,dite_eq_right hs,sub_self,norm_zero]
    positivity

/-- Bounded genus/cusp ratio makes the Gaussian cutoff error uniform after
paper normalization. The bound also holds before the stable range. -/
theorem actual_wp_normalized_heat_orbital_gaussian_tail (K : Set ℂ) (hK : IsCompact K)
    (hKre : ∀ z ∈ K, 0 < z.re) (a : ℝ) (ha : 0 ≤ a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {g n : ℕ}, (g : ℝ) / (n : ℝ) ≤ a →
      ∀ (X : G.Moduli g n (fun _ => 0)) (R : ℝ) (hR : 2 ≤ R) (z : ℂ), z ∈ K →
      ‖actualWpFullHeatOrbital W X z / (n : ℂ) - actualWpCompactHeatOrbital W X R hR z / (n : ℂ)‖ ≤
        C * Real.exp (-c * R ^ 2) := by
  obtain ⟨C,c,hC,hc',h⟩ := actual_wp_heat_orbital_gaussian_tail W K hK hKre
  refine ⟨C*(2*Real.pi*(2*a+1)),c,by positivity,hc',?_⟩
  intro g n hgn X R hR z hz
  rw [←sub_div,norm_div,Complex.norm_natCast]
  by_cases hn : n = 0
  · simp [hn]
    positivity
  · have hnR : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have hg := (div_le_iff₀ hnR).mp hgn
    apply (div_le_iff₀ hnR).mpr
    refine (h X R hR z hz).trans ?_
    have hArea : 2*(g:ℝ)+(n:ℝ) ≤ (2*a+1)*(n:ℝ) := by linarith
    calc
      _ ≤ C*(2*Real.pi*((2*a+1)*(n:ℝ)))*Real.exp (-c*R^2) := by gcongr
      _ = _ := by ring

end WP.V5.Stage1.RegularizedHeat
