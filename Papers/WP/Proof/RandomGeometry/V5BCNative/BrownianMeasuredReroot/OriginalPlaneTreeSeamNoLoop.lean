import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSeamCrossing
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldComplete

/-! A protected plateau excludes nonzero winding loops centered at first records. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {c : CyclicLabelledContour V} {E A K R G : ℕ} {cap D x : ℤ}
    {t : Forest}

theorem protected_chain_blocked
    (hr : Region c 0 E cap A t x)
    (hc : Chain K R D (wallPattern K R (G + 2)) x t)
    (hR : 2 ≤ R) (hG : 0 < G) (hh : cap ≤ band K R) :
    Blocked c E (-3 * band K R) cap (G * (R / 2)) := by
  obtain ⟨l, r, hu, hv⟩ := chain_shields hc (wallPattern_legal _ _ _) hr.2.1 hr.2.2.1
  obtain ⟨u, v, huv, hl, hh', hb⟩ := shield_interior hR hG hu hv
  exact blocked_of_shield hr.2.2.2.1 hr.2.2.2.2 hh hb hr.2.1 huv hl hh'

theorem no_twist_of_chain {a : FiniteLabelledContour V E} {i : Fin E} {N : ℕ}
    (hr : Region a.contour 0 E cap A t x)
    (hc : Chain K R D (wallPattern K R (G + 2)) x t)
    (hR : 2 ≤ R) (hG : 0 < G) (hh : cap ≤ band K R)
    (hm : a.contour.pointedLabel none < -3 * band K R) (h₀ : cap < z a (start a))
    (hf : first a i) (hn : N ≤ G * (R / 2))
    (hl : -3 * band K R ≤ z a i - (N / 2 : ℕ)) (hu : z a i + (N / 2 : ℕ) ≤ cap) :
    ¬Twists a (some (a.vertex i)) N := by
  intro ht
  have hs := first_side hf (show -3 * band K R ≤ z a i by omega)
  exact ht.crossing hl hu hm h₀ hs hn (protected_chain_blocked hr hc hR hG hh)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
