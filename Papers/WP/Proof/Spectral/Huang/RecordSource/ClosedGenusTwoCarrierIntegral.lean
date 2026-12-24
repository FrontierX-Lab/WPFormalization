import Papers.WP.Proof.Spectral.Huang.RecordSource.ClosedGenusTwoTypedCarrierSupport
import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalTypedCarrierIntegral

/-! Exact signed (J.15) in closed genus two outside the supported carrier
types. Both the actual source statistic and the printed carrier integral
vanish, by the same finite cut classification. -/

noncomputable section
set_option autoImplicit false
set_option linter.style.setOption false
set_option linter.style.openClassical false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option warningAsError true
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
namespace WP.V5.Spectral.TypedCarrier

open Set MeasureTheory WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.GenuineChildCut WP.V5.HuangLinearity
open WP.V5.SourceLabels WP.V5.SourceSlotRealization
open WP.V5.GlobalAllocation WP.V5.CutEdgeReindex WP.V5.OrbitalRankless
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.RootedGenus WP.Critical.CutGraphData
open WP.V5.Stage1.CarrierCount WP.V5.RootRegularity
open WP.V5.Spectral.OriginalCarrierKernel
open scoped _root_.Classical BigOperators ENNReal UpperHalfPlane MatrixGroups

private theorem closed_genus_two_pattern_supported {h a k : ℕ}
    (p : SlotPattern k) (z : RootCuspAssignments p 2 h a (n := 0)) :
    a = 0 ∧ ((h = 1 ∧ k = 1) ∨ (h = 0 ∧ k = 3)) := by
  let D := (skeleton p).cutData z.val.val.1 z.val.val.2
  let r := Fintype.card p.Edge
  have hStable : ∀ c, Stable (D.genus c) (D.boundaryCount c) :=
    (Finset.mem_filter.mp z.val.property).2
  have hEuler : (∑ c, D.genus c) + r + 1 = 2 + D.components := by
    simpa only [edgePullback_refl] using
      allocated_descriptor_euler p 2 h z.val (Equiv.refl (Fin r))
  have hExt : 1 < D.components := by
    obtain ⟨b, hb⟩ := p.hasExterior
    let _ : Nonempty (Block p) := ⟨⟨b,hb⟩⟩
    change 1 < Fintype.card (Unit ⊕ Block p)
    rw [Fintype.card_sum, Fintype.card_unit]
    exact Nat.lt_add_of_pos_right Fintype.card_pos
  have hg : D.genus (root p) = h := complete_root_genus p 2 h z.val
  have hA : cuspCount D (root p) = a :=
    (cuspCount_histogram (skeleton p) z.val.val.1 z.val.val.2 (root p)).trans z.property
  have hZero : cuspCount D (root p) = 0 := by
    unfold cuspCount
    let _ : IsEmpty {i : Fin 0 // D.cuspVertex i = root p} := ⟨fun i => i.val.elim0⟩
    exact Fintype.card_eq_zero
  have hK : D.boundaryCount (root p) = k := by
    rw [boundaryCount_eq, hZero, zero_add]
    exact source_root_degree p
  refine ⟨hA.symm.trans hZero, ?_⟩
  have hTopo := (closed_genus_two_proper_carrier_cut D hStable hEuler hExt).2.2.2 (root p)
  rcases hTopo with hp | ht
  · exact Or.inr ⟨hg.symm.trans hp.1, hK.symm.trans hp.2⟩
  · exact Or.inl ⟨hg.symm.trans ht.1, hK.symm.trans ht.2⟩

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB)
  (M : HuangBorderedModuliFamily.{u,v,w} G)
  (Top : MulticurveTopology.{u,v,w,z} G H)

include Top in
private theorem closed_genus_two_actual_fixed_carrier_zero
    (hst : Stable 2 0) (h a k : ℕ) (f : ℝ → ℝ) (T : ℝ)
    (hOff : ¬ (a = 0 ∧ ((h = 1 ∧ k = 1) ∨ (h = 0 ∧ k = 3)))) :
    originalWPFixedCarrierOrbital A hcA W₀ hst h a k f T = fun _ => 0 := by
  funext X
  unfold originalWPFixedCarrierOrbital
  dsimp only
  let beta := Classical.choose (WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels A hcA W₀ 2 0 hst)
  let l := chosenSourceLift (A.model 2 0 X).surface
  let L := ⌊2 * T / Real.pi⌋₊ + 2
  have hp (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x) :
      originalTypedCarrierOrbital (A.model 2 0 X) (hcA 2 0 X) l (beta X) h a k φ T = 0 := by
    have hNN := original_typed_carrier_eq_finite_shapes A hcA W₀ Top beta hst h a k φ T L le_rfl X
    have hRight : (∑ r ∈ Finset.range (L + 1), (r.factorial : ℝ≥0∞)⁻¹ *
        ∑ o : Top.Orbit 2 0 r, actualTypedStarShape A hcA beta (Top.cut o) (2 * T) h a k φ T X) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      apply mul_eq_zero_of_right _
      apply Finset.sum_eq_zero
      intro o _
      rw [closed_genus_two_original_carrier_zero_off_support Top A hcA beta o (2 * T) h a k φ T
        (fun ⟨ha,hr⟩ => hOff ⟨ha, by
          rcases hr with h1 | h2 | h3
          · exact Or.inl h1.2
          · exact Or.inr h2.2
          · exact Or.inr h3.2⟩)]
    have hRead := original_typed_carrier_orbital_ofReal W₀ (A.model 2 0 X) (hcA 2 0 X)
      (SB.regularity 2 0 hst X) l (beta X) h a k φ T hφ
    have hz := hRead.trans (hNN.trans hRight)
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hz)
      (original_typed_carrier_orbital_nonnegative _ _ _ _ h a k φ T hφ)
  let fp (x : ℝ) := max (f x) 0
  let fn (x : ℝ) := max (-f x) 0
  have hd := original_typed_carrier_orbital_sub W₀ (A.model 2 0 X) (hcA 2 0 X)
    (SB.regularity 2 0 hst X) l (beta X) h a k fp fn T
  rw [show (fun x => fp x - fn x) = f from (test_eq_pos_sub_neg f).symm,
    hp fp (fun _ => le_max_right _ _), hp fn (fun _ => le_max_right _ _), sub_zero] at hd
  exact hd

include Top in
/-- The original signed normalized (J.15) at the exceptional signature,
for the carrier types excluded by the physical and nominal support. -/
theorem closed_genus_two_wp_fixed_carrier_integral_J15_off_support
    (hst : Stable 2 0) (h a k : ℕ) (hs : Stable h (a + k))
    (f : ℝ → ℝ) (T : ℝ)
    (hOff : ¬ (a = 0 ∧ ((h = 1 ∧ k = 1) ∨ (h = 0 ∧ k = 3)))) :
    Integrable (originalWPFixedCarrierOrbital A hcA W₀ hst h a k f T) (wpProbability G 2 0) ∧
    (∫ X, originalWPFixedCarrierOrbital A hcA W₀ hst h a k f T X ∂wpProbability G 2 0) =
      huangCarrierIntegral G M 2 0 h a k hs f T := by
  rw [closed_genus_two_actual_fixed_carrier_zero A hcA W₀ Top hst h a k f T hOff]
  refine ⟨integrable_zero _ _ _, ?_⟩
  rw [integral_zero, huangCarrierIntegral, ← Equiv.sum_comp (slotPatternEquivCarrierPattern k)]
  symm
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun p _ => ?_))
  have : IsEmpty (RootCuspAssignments p 2 h a (n := 0)) :=
    ⟨fun z => hOff (closed_genus_two_pattern_supported p z)⟩
  let Q := slotPatternEquivCarrierPattern k p
  let positive := {y : Q.Edge → ℝ | ∀ e, 0 < y e}
  have hPositive : MeasurableSet positive := by
    rw [show positive = ⋂ e : Q.Edge, {y : Q.Edge → ℝ | 0 < y e} by
      ext y; simp [positive]]
    exact MeasurableSet.iInter fun e => measurableSet_lt measurable_const (measurable_pi_apply e)
  change (∫ y in positive, huangCarrierFibre G M h a k hs (Q.slotLengths y) f T *
    actualCarrierKernel G Q 2 0 h a (Q.slotLengths y)) = 0
  calc
    _ = ∫ _ in positive, (0 : ℝ) := by
      apply setIntegral_congr_fun hPositive
      intro y hy
      dsimp only
      let y₀ : PositiveLengths (Fintype.card p.Edge) :=
        ⟨fun i => y ((edgeLab p).symm i), fun i => hy ((edgeLab p).symm i)⟩
      have hSlots : (sourceRootLengths p y₀).val = Q.slotLengths y := by
        change p.slotLengths (fun e => y₀.val (edgeLab p e)) = _
        rw [show (fun e => y₀.val (edgeLab p e)) = y from
          funext (fun e => congrArg y ((edgeLab p).symm_apply_apply e))]
        exact native_slots_eq_huang p y
      have hKernel := native_critical_boundary_kernel_J13 G (g := 2) (n := 0) p hs y₀
      dsimp only at hKernel
      rw [← hSlots, hKernel, ← root_cusp_volume_sum (G := G) (n := 0) p 2 h a y₀,
        Finset.sum_of_isEmpty, zero_div, mul_zero, mul_zero]
    _ = 0 := by simp

end WP.V5.Spectral.TypedCarrier
