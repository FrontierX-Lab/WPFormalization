import Papers.WP.Proof.Local.ConformalWitness.ChordScreen.AlternatingDeterminant

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ChordScreen

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Stage1
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.RootedGeodesics
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.Topology.StandardOrientable

/-- Actual positive rooted axes with proved whole fibers give the ORIGINAL
finite FULL-window geometric screen, including all original parameters and
actual four-ray alternation. No topology or screen conclusion is a field. -/
theorem axes_alternatingPair (Gamma : SurfaceGroup) (a b : PSL2) (c d : ℝ → ℍ)
    (haG : a ∈ Gamma.val.group) (hbG : b ∈ Gamma.val.group)
    (hc : Isometry c) (hd : Isometry d) (P Q : ℝ) (hp : 0 < P) (hq : 0 < Q)
    (hc0 : c 0 = UpperHalfPlane.I) (hd0 : d 0 = UpperHalfPlane.I)
    (htc : ∀ r : ℝ, a • c r = c (r + P)) (htd : ∀ r : ℝ, b • d r = d (r + Q))
    (hselfc : ∀ x y : ℝ, x ∈ Icc 0 P → y ∈ Icc 0 P →
      projection Gamma (c x) = projection Gamma (c y) →
      x = y ∨ (x = 0 ∧ y = P) ∨ (x = P ∧ y = 0))
    (hselfd : ∀ x y : ℝ, x ∈ Icc 0 Q → y ∈ Icc 0 Q →
      projection Gamma (d x) = projection Gamma (d y) →
      x = y ∨ (x = 0 ∧ y = Q) ∨ (x = Q ∧ y = 0))
    (hcross : ∀ x y : ℝ, x ∈ Icc 0 P → y ∈ Icc 0 Q →
      projection Gamma (c x) = projection Gamma (d y) →
      (x = 0 ∨ x = P) ∧ (y = 0 ∨ y = Q)) :
    ∃ n : ℕ, alternatingPair Gamma n := by
  have hfa := axis_chord_self_fibers Gamma a c hc P hp hc0 htc hselfc
  have hfb := axis_chord_self_fibers Gamma b d hd Q hq hd0 htd hselfd
  have hfc := axis_chord_cross_fibers Gamma a b c d hc hd P Q hp hq hc0 hd0 htc htd hcross
  obtain ⟨ha, hai, hopA⟩ := positive_axis_opposite_rays a c hc P hp hc0 htc
  obtain ⟨hb, hbi, hopB⟩ := positive_axis_opposite_rays b d hd Q hq hd0 htd
  have hr := alternatingRays_of_opposite Gamma a b hbG ha hai hb hbi hopA hopB hfc
  obtain ⟨na, hna⟩ := exists_rootScreen a
  obtain ⟨nb, hnb⟩ := exists_rootScreen b
  let n := max na nb
  have hna' : rootScreen n a := fun t => (hna t).trans (by exact_mod_cast (le_max_left na nb))
  have hnb' : rootScreen n b := fun t => (hnb t).trans (by exact_mod_cast (le_max_right na nb))
  refine ⟨n, ![a, b], ⟨?_, hna', hnb', hfa, hfb, hfc⟩, hr⟩
  intro i
  fin_cases i
  · exact haG
  · exact hbG

/-- Any SAME original compact actual handle has a genuine finite original
FULL-window alternating witness after an actual frame change. The axes,
phases, primitive deck endpoints and all fibers are produced internally. -/
theorem actual_handle_alternatingPair (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (_hK : IsCompact K)
      (_E : PairModel K {p | p.val ∈ frontier K} 1 1),
      ∃ (h : PSL2) (n : ℕ), alternatingPair (reframedSurface Gamma h) n := by
  let := nativeMetric Gamma
  intro K hK E
  obtain ⟨l, hd, hf, u, v, _, _, _, _, _, _, _, _, _, _, hroot⟩ :=
    actual_handle_rooted_geodesic_pair Gamma K hK E
  let := hd
  let := hf
  obtain ⟨s, t, delta, hc0, hd0, hci, hdi, hmem0, hmem1, htrans0, htrans1, hu, hv, hcross⟩ := hroot
  let h := modelFrame (u.axis s, 0)
  obtain ⟨n, hn⟩ := axes_alternatingPair (reframedSurface Gamma h)
    (framedDeck Gamma l h 1 u) (framedDeck Gamma l h delta⁻¹ v)
    (framedAxis Gamma l h 1 u s) (framedAxis Gamma l h delta⁻¹ v t)
    hmem0 hmem1 hci hdi u.period v.period u.period_pos v.period_pos
    hc0 hd0 htrans0 htrans1 hu hv hcross
  exact ⟨h, n, hn⟩

end WP.V5.Local.ConformalWitness.ChordScreen
