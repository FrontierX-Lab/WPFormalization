import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ReflectedScreenedCap
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameCap
import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.IntegratedDensityBound

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set
open scoped UpperHalfPlane ENNReal
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Stage1
open WP.V5.Local.ConformalWitness.BadCapMultiplicity

/-- Reflection saturation preserves precisely the physical area selected
by the original genus-zero Fricke reference. -/
theorem actual_intrinsic_fricke_screen_side_area
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {SB : SourceBundle A hc}
    (j : ℕ) {hRef : WP.Stable 0 (j+3)} (ref : ClassicalWPTypeSource SB 0 (j+3) hRef)
    (Z : Set (Fin (j+3))) (σ : Set (TotalModuli ref.referencePeripheral Z))
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1)) (d L t : ℝ)
    (hScreen : intrinsicFrickeScreenedSide ref.referencePeripheral Z σ (j+2) d L t p) :
    waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 = ENNReal.ofReal (localFiniteCapArea j) := by
  let area₀ := ENNReal.ofReal (2 * Real.pi * (2 * ((0 : ℕ) : ℝ) + ((j+3 : ℕ) : ℝ) - 2))
  have hArea (r : WaistSideRoot) (lr : SL2Lift (Deck r.val.1.1))
      (hr : frickeScreenedSide ref.referencePeripheral Z σ (j+2) d L t r) :
      waistOpenSideArea r.val.1.1 r.val.1.2 r.val.2 = area₀ :=
    (actual_fricke_screened_cap_area_and_boundary ref σ r lr
      (waistSideInheritedLift r lr) (j+2) d L t hr).2.1
  have hA : waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 = area₀ := by
    rcases (intrinsicFrickeScreenedSide_iff_reflected ref.referencePeripheral Z σ
      (j+2) d L t p).mp hScreen with h | h
    · exact hArea p l h
    · let Δr := reflectedSurface p.val.1.1
      let lr := CoherentLift.classicalLift (Deck Δr) Δr.property.2
      obtain ⟨_,_,hRefl,_,_⟩ := actual_cap_side_geometry_isometric
        p Δr verticalReflectIsometry (reflectedSurface_deck_conjugacy p.val.1.1) l lr
      exact hRefl.symm.trans (hArea (reflectedWaistSideRoot p) lr h)
  rw [hA]
  unfold area₀ localFiniteCapArea
  congr 1
  push_cast
  ring

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
