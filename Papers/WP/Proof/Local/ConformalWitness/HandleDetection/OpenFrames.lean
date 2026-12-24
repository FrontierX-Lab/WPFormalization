import Papers.WP.Proof.Local.ConformalWitness.HandleDetection.FrameTransport

noncomputable section
open Set Topology Filter
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.HandleDetection

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ShortNetwork
open WP.V5.Local.ConformalWitness.OpenRootScreens
open WP.Topology.StandardOrientable

/-- The actual normalized vector is continuous precisely where its actual
endpoint vector is nonzero. No global continuity at zero is claimed. -/
theorem continuousAt_radialDirection {a : PSL2} (ha : radialVector a ≠ 0) :
    ContinuousAt radialDirection a :=
  ((continuous_radialVector.continuousAt.norm).inv₀ (norm_ne_zero_iff.mpr ha)).smul
    continuous_radialVector.continuousAt

/-- The ORIGINAL strict four-ray condition is genuinely OPEN on the actual
PSL tuple space, because all four zero endpoints are explicitly excluded. -/
theorem isOpen_alternatingRays : IsOpen {a : Fin 2 → PSL2 | alternatingRays a} := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have h0 : Continuous (fun b : Fin 2 → PSL2 => radialVector (b 0)) :=
    continuous_radialVector.comp (continuous_apply (0 : Fin 2))
  have h1 : Continuous (fun b : Fin 2 → PSL2 => radialVector (b 1)) :=
    continuous_radialVector.comp (continuous_apply (1 : Fin 2))
  have hi0 : Continuous (fun b : Fin 2 → PSL2 => radialVector ((b 0)⁻¹)) :=
    continuous_radialVector.comp (continuous_apply (0 : Fin 2)).inv
  have hi1 : Continuous (fun b : Fin 2 → PSL2 => radialVector ((b 1)⁻¹)) :=
    continuous_radialVector.comp (continuous_apply (1 : Fin 2)).inv
  have hn0 := (isClosed_eq h0 continuous_const).isOpen_compl.mem_nhds ha.1
  have hni0 := (isClosed_eq hi0 continuous_const).isOpen_compl.mem_nhds ha.2.1
  have hn1 := (isClosed_eq h1 continuous_const).isOpen_compl.mem_nhds ha.2.2.1
  have hni1 := (isClosed_eq hi1 continuous_const).isOpen_compl.mem_nhds ha.2.2.2.1
  have d0 : ContinuousAt (fun b : Fin 2 → PSL2 => radialDirection (b 0)) a := (continuousAt_radialDirection ha.1).comp (f := fun b : Fin 2 → PSL2 => b 0) (x := a) (continuous_apply (0 : Fin 2)).continuousAt
  have d1 : ContinuousAt (fun b : Fin 2 → PSL2 => radialDirection (b 1)) a := (continuousAt_radialDirection ha.2.2.1).comp (f := fun b : Fin 2 → PSL2 => b 1) (x := a) (continuous_apply (1 : Fin 2)).continuousAt
  have di0 : ContinuousAt (fun b : Fin 2 → PSL2 => radialDirection ((b 0)⁻¹)) a := (continuousAt_radialDirection ha.2.1).comp (f := fun b : Fin 2 → PSL2 => (b 0)⁻¹) (x := a) (continuous_apply (0 : Fin 2)).continuousAt.inv
  have di1 : ContinuousAt (fun b : Fin 2 → PSL2 => radialDirection ((b 1)⁻¹)) a := (continuousAt_radialDirection ha.2.2.2.1).comp (f := fun b : Fin 2 → PSL2 => (b 1)⁻¹) (x := a) (continuous_apply (1 : Fin 2)).continuousAt.inv
  have c0 := continuous_complexCross.continuousAt.comp ((di0.sub d0).prodMk (d1.sub d0))
  have c1 := continuous_complexCross.continuousAt.comp ((di0.sub d0).prodMk (di1.sub d0))
  have hneg := (c0.mul c1).eventually (isOpen_Iio.mem_nhds ha.2.2.2.2)
  filter_upwards [hn0, hni0, hn1, hni1, hneg] with b hb0 hbi0 hb1 hbi1 hbn
  exact ⟨hb0, hbi0, hb1, hbi1, hbn⟩

/-- Exact composition of ORIGINAL subgroup reframing. -/
theorem reframedSurface_mul (Gamma : SurfaceGroup) (h k : PSL2) :
    reframedSurface (reframedSurface Gamma h) k = reframedSurface Gamma (h * k) := by
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  ext a
  change h * (k * a * k⁻¹) * h⁻¹ ∈ Gamma.val.group ↔
    (h * k) * a * (h * k)⁻¹ ∈ Gamma.val.group
  have he : h * (k * a * k⁻¹) * h⁻¹ = (h * k) * a * (h * k)⁻¹ := by group
  rw [he]

/-- Every TRUE open moving-root witness gives a nonempty OPEN neighborhood
of COMPLETE original PSL frames, not only angle-zero coordinates. -/
theorem exists_open_frame_witness (Gamma : SurfaceGroup) (a b : PSL2)
    (ha : a ∈ Gamma.val.group) (hb : b ∈ Gamma.val.group) (hr : alternatingRays ![a, b])
    (U : Set ℍ) (hU : IsOpen U) (hUI : UpperHalfPlane.I ∈ U)
    (hgood : ∀ x ∈ U, movingGood Gamma a b x) :
    ∃ V : Set PSL2, IsOpen V ∧ 1 ∈ V ∧
      ∀ k ∈ V, ∃ n : ℕ, alternatingPair (reframedSurface Gamma k) n := by
  let tuple (k : PSL2) : Fin 2 → PSL2 := ![k⁻¹ * a * k, k⁻¹ * b * k]
  have hc0 : Continuous (fun k : PSL2 => k⁻¹ * a * k) :=
    (continuous_inv.mul continuous_const).mul continuous_id
  have hc1 : Continuous (fun k : PSL2 => k⁻¹ * b * k) :=
    (continuous_inv.mul continuous_const).mul continuous_id
  have htuple : Continuous tuple := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  have hroot : Continuous (fun k : PSL2 => k • UpperHalfPlane.I) := by fun_prop
  let V := (fun k : PSL2 => k • UpperHalfPlane.I) ⁻¹' U ∩
    tuple ⁻¹' {p | alternatingRays p}
  have hV : IsOpen V := (hU.preimage hroot).inter (isOpen_alternatingRays.preimage htuple)
  refine ⟨V, hV, ⟨?_, ?_⟩, ?_⟩
  · change (1 : PSL2) • UpperHalfPlane.I ∈ U
    simpa only [one_smul] using hUI
  · change alternatingRays (tuple 1)
    simpa only [tuple, inv_one, one_mul, mul_one] using hr
  · intro k hk
    have hfib := movingGood_reframe_fibers Gamma a b k (hgood _ hk.1)
    have hma : k⁻¹ * a * k ∈ (reframedSurface Gamma k).val.group := by
      rw [mem_reframedSurface]
      have h : k * (k⁻¹ * a * k) * k⁻¹ = a := by group
      rwa [h]
    have hmb : k⁻¹ * b * k ∈ (reframedSurface Gamma k).val.group := by
      rw [mem_reframedSurface]
      have h : k * (k⁻¹ * b * k) * k⁻¹ = b := by group
      rwa [h]
    obtain ⟨na, hna⟩ := exists_rootScreen (k⁻¹ * a * k)
    obtain ⟨nb, hnb⟩ := exists_rootScreen (k⁻¹ * b * k)
    let n := max na nb
    have hna' : rootScreen n (k⁻¹ * a * k) :=
      fun t => (hna t).trans (by exact_mod_cast (le_max_left na nb))
    have hnb' : rootScreen n (k⁻¹ * b * k) :=
      fun t => (hnb t).trans (by exact_mod_cast (le_max_right na nb))
    refine ⟨n, tuple k, ⟨?_, hna', hnb', hfib.1, hfib.2.1, hfib.2.2⟩, hk.2⟩
    intro i
    fin_cases i
    · exact hma
    · exact hmb

/-- An actual compact physical (1,1) handle supplies a TRUE nonempty open
set of actual good frames on the SAME original subgroup. -/
theorem actual_handle_open_frame_witness (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (_hK : IsCompact K)
      (_E : PairModel K {p | p.val ∈ frontier K} 1 1),
      ∃ (h0 : PSL2) (V : Set PSL2), IsOpen V ∧ h0 ∈ V ∧
        ∀ h ∈ V, ∃ n : ℕ, alternatingPair (reframedSurface Gamma h) n := by
  let := nativeMetric Gamma
  intro K hK E
  obtain ⟨h0, a, b, U, ha, hb, hr, hU, hUI, hgood⟩ := actual_handle_open_moving_chords Gamma K hK E
  obtain ⟨V, hVo, hV1, hVg⟩ := exists_open_frame_witness (reframedSurface Gamma h0)
    a b ha hb hr U hU hUI hgood
  let W := (fun k : PSL2 => h0 * k) '' V
  refine ⟨h0, W, (Homeomorph.mulLeft h0).isOpenMap V hVo, ⟨1, hV1, mul_one h0⟩, ?_⟩
  rintro h ⟨k, hk, rfl⟩
  obtain ⟨n, hn⟩ := hVg k hk
  exact ⟨n, by simpa only [reframedSurface_mul] using hn⟩

end WP.V5.Local.ConformalWitness.HandleDetection
