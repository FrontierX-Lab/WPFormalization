import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceDominated

/-! Squeeze the full orbifold mass on each opening, with a uniform tail estimate. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory Function
open scoped ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.GenuineChildCut WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift
open Leading


namespace Opening

variable {S : Fixed} (T : Opening S)

local notation "Z" => PositiveFNDomain S.g S.n
local notation "m" => positiveCoordinateMeasure S.g S.n


theorem tendsto_mass :
    Tendsto (fun k => (T.surface (T.step k)).ν univ) atTop (𝓝 (S.ν univ)) := by
  classical
  obtain ⟨J,hJ,D,hD⟩ := catalogue_exists S
  let _ := Fintype.ofFinite J
  obtain ⟨B,hB⟩ := T.uniform D hD
  refine (ENNReal.tendsto_nhds (measure_ne_top S.ν univ)).mpr ?_
  intro ε hε
  have hh := ENNReal.half_pos hε.ne'
  obtain ⟨t,e,he,hδ,ht⟩ := trim_exists (g := S.g) (n := S.n) B
    (ENNReal.div_pos hh.ne' (ENNReal.natCast_ne_top (Fintype.card J)))
  have hu (x : T.Param) :
      approx (T.surface x) D t.w ≤ (T.surface x).ν univ ∧
      (T.surface x).ν univ ≤ approx (T.surface x) D t.w + ε / 2 := by
    obtain ⟨ha,hb⟩ := approx_bounds (T.surface x) D (hB x) t e he ht
    exact ⟨ha,hb.trans (add_le_add_right (ENNReal.mul_le_of_le_div' hδ.le) _)⟩
  have hl : approx S D t.w ≤ S.ν univ := (hu T.origin).1
  have hr : S.ν univ ≤ approx S D t.w + ε / 2 := (hu T.origin).2
  have hn : approx S D t.w ≠ ⊤ := (hl.trans_lt (measure_lt_top _ _)).ne
  filter_upwards [(ENNReal.tendsto_nhds hn).mp (T.tendsto_approx D t) _ hh] with k hk
  obtain ⟨ha,hb⟩ := hu (T.step k)
  refine ⟨tsub_le_iff_right.mpr ?_,?_⟩
  · calc
      _ ≤ _ := hr
      _ ≤ ((T.surface (T.step k)).ν univ + ε / 2) + ε / 2 :=
        add_le_add_left (tsub_le_iff_right.mp (hk.1.trans ha)) _
      _ = _ := by rw [add_assoc,ENNReal.add_halves]
  calc
    _ ≤ _ := hb
    _ ≤ (S.ν univ + ε / 2) + ε / 2 :=
      add_le_add_left (hk.2.trans (add_le_add_left hl _)) _
    _ = _ := by rw [add_assoc,ENNReal.add_halves]

theorem tendsto_actual :
    Tendsto (fun k => actualWPModuliMeasure S.g S.n (T.point k) univ)
      atTop (𝓝 (actualWPModuliMeasure S.g S.n S.L univ)) := by
  have h := T.tendsto_mass
  simp_rw [Fixed.measure_volume] at h
  exact h

end Opening


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
