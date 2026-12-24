import Papers.WP.Proof.Geometry.ActualContactFermiFootDifference
import Papers.WP.Proof.Geometry.ActualSelectedPieceContactWords

/-! The original minimizing arc is radial in each endpoint's actual Fermi
frame. Advancing the longitudinal edge at this radial speed gives the
literal simultaneous frontier path. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.FiniteCut

/-- Every point of a minimizing connector has the same closest foot on
the starting boundary and its distance from that boundary equals elapsed
distance. The sign is fixed by the actual endpoint in the frame. -/
theorem actual_minimizing_contact_fermi_radial
    (G : SL(2, ℝ)) (hG : 2 < |Matrix.trace G.val|)
    (a : ℝ → ℍ) (ha : Isometry a) (u ell : ℝ) (hEll : 0 < ell)
    (hStart : hyperbolicAxis G hG u = a 0)
    (hClosest : ∀ w, ell ≤ dist (hyperbolicAxis G hG w) (a ell)) :
    let e := axialFermiChart G hG
    |(e (a ell)).1| = ell ∧ ∀ t ∈ Icc 0 ell,
      e (a t) = ((e (a ell)).1 * (t / ell), u / translationLength G) := by
  intro e
  let L := range (hyperbolicAxis G hG)
  have hStartDist (t : ℝ) (ht : t ∈ Icc 0 ell) : dist (a 0) (a t) = t := by
    rw [ha.dist_eq,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht.1]
  have hEndDist (t : ℝ) (ht : t ∈ Icc 0 ell) : dist (a t) (a ell) = ell-t := by
    rw [ha.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2),neg_sub]
  have hFoot (t : ℝ) (ht : t ∈ Icc 0 ell) (w : ℝ) :
      t ≤ dist (hyperbolicAxis G hG w) (a t) := by
    have hTri := dist_triangle (hyperbolicAxis G hG w) (a t) (a ell)
    linarith only [hTri,hEndDist t ht,hClosest w]
  have hDist (t : ℝ) (ht : t ∈ Icc 0 ell) : infDist (a t) L = t := by
    apply le_antisymm
    · have h := infDist_le_dist_of_mem (show a 0 ∈ L from ⟨u,hStart⟩) (x := a t)
      rw [dist_comm,hStartDist t ht] at h
      exact h
    · apply (Metric.le_infDist (show L.Nonempty from range_nonempty _)).mpr
      rintro _ ⟨w,rfl⟩
      rw [dist_comm]
      exact hFoot t ht w
  let f : ℝ → ℝ := fun t => (e (a t)).1
  have hAbs (t : ℝ) (ht : t ∈ Icc 0 ell) : |f t| = t :=
    (actual_upstairs_distance_Fermi G hG (a t)).symm.trans (hDist t ht)
  have hLast := hAbs ell ⟨hEll.le,le_rfl⟩
  refine ⟨hLast,?_⟩
  intro t ht
  have hAng := actual_fermi_longitudinal_eq_closest_foot G hG (a t) u (fun w => by
    rw [hStart,hStartDist t ht]
    exact hFoot t ht w)
  apply Prod.ext _ hAng
  change f t = f ell * (t / ell)
  by_cases ht0 : t = 0
  · subst t
    rw [abs_eq_zero.mp (hAbs 0 ⟨le_rfl,hEll.le⟩),zero_div,mul_zero]
  have htPos := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hNZ (s : ℝ) (hs : s ∈ Ioc 0 ell) : f s ≠ 0 := by
    intro he
    have h := hAbs s ⟨hs.1.le,hs.2⟩
    rw [he,abs_zero] at h
    exact hs.1.ne h
  have hSign := same_strict_sign (isPreconnected_Ioc (a := (0 : ℝ)) (b := ell))
    f (continuous_fst.comp (e.continuous.comp ha.continuous)).continuousOn
    hNZ t ell ⟨htPos,ht.2⟩ ⟨hEll,le_rfl⟩
  have hT := hAbs t ht
  rcases hSign with h | h
  · rw [abs_of_pos h.1] at hT
    rw [abs_of_pos h.2] at hLast
    rw [hT,hLast]
    field_simp
  · rw [abs_of_neg h.1] at hT
    rw [abs_of_neg h.2] at hLast
    rw [show f t = -t by linarith only [hT],show f ell = -ell by linarith only [hLast]]
    field_simp

/-- At any fixed signed radial depth, the physical angular path is
Lipschitz with precisely the cosh bound from the genuine Fermi metric. -/
theorem actual_fermi_front_path_lipschitz
    (G : SL(2, ℝ)) (hG : 2 < |Matrix.trace G.val|) (r u : ℝ) :
    LipschitzWith ⟨Real.cosh r,(Real.cosh_pos r).le⟩
      (fun t : ℝ => (axialFermiChart G hG).symm (r,(u+t) / translationLength G)) := by
  let e := axialFermiChart G hG
  let v (t : ℝ) := e.symm (r,(u+t) / translationLength G)
  have hv (t : ℝ) : e (v t) = (r,(u+t) / translationLength G) := e.apply_symm_apply _
  have hRad (t : ℝ) :
      Real.arsinh (coordinates G hG (v t)).1 = r := by
    have h := congrArg Prod.fst (hv t)
    rwa [axialFermiChart_formula] at h
  have hAng (t : ℝ) :
      (coordinates G hG (v t)).2 = u+t - Real.log (Real.cosh r) := by
    have h := congrArg Prod.snd (hv t)
    rw [axialFermiChart_formula] at h
    change ((coordinates G hG (v t)).2 +
      Real.log (Real.cosh (Real.arsinh (coordinates G hG (v t)).1))) /
        translationLength G = (u+t) / translationLength G at h
    rw [hRad] at h
    have hh := (div_left_inj' (translationLength_pos G hG).ne').mp h
    linarith only [hh]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hs : (coordinates G hG (v x)).1 = (coordinates G hG (v y)).1 :=
    Real.arsinh_injective ((hRad x).trans (hRad y).symm)
  have hD := actual_fermi_front_angular_displacement_le G hG (v x) (v y) hs
  rw [actual_upstairs_distance_Fermi,show (e (v x)).1 = r from congrArg Prod.fst (hv x),
    Real.cosh_abs,hAng x,hAng y,show u+y - Real.log (Real.cosh r) -
      (u+x - Real.log (Real.cosh r)) = y-x by ring] at hD
  change dist (v x) (v y) ≤ Real.cosh r * dist x y
  simpa only [Real.dist_eq,abs_sub_comm] using hD

end WP.V5.Stage1.FermiCollar
