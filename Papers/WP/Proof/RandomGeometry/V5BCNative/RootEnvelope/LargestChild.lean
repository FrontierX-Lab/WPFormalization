import Papers.WP.Proof.RandomGeometry.V5BCNative.RootEnvelope.PortBound

/-! Largest-child cover and the actual finite-root size convolution envelope.
The ordinary measure is fixed; its probability normalization is the explicit
independent BC premise, not an arbitrary model field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.RootEnvelope
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw

theorem exists_large_child (n : ℕ) (d : FiniteForestSeed) (hsize : forestLeafCount d = n) :
    ∃ I : BlackPort d.1, n-redBit d.1 ≤ blackPorts d.1 * (d.2.2 I).1.numLeaves := by
  classical
  have hcard : 0 < Fintype.card (BlackPort d.1) := by
    simpa only [blackPorts,Nat.card_eq_fintype_card] using blackPorts_pos d.1
  letI : Nonempty (BlackPort d.1) := Fintype.card_pos_iff.mp hcard
  obtain ⟨I,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (BlackPort d.1))
    (fun j => (d.2.2 j).1.numLeaves) Finset.univ_nonempty
  have hs : (∑ j : BlackPort d.1, (d.2.2 j).1.numLeaves) ≤
      blackPorts d.1 * (d.2.2 I).1.numLeaves := by
    calc
      _ ≤ ∑ _ : BlackPort d.1, (d.2.2 I).1.numLeaves :=
        Finset.sum_le_sum (fun j _ => hmax j (Finset.mem_univ _))
      _ = _ := by simp [blackPorts,Nat.card_eq_fintype_card]
  unfold forestLeafCount at hsize
  exact ⟨I,by omega⟩

theorem size_event_subset_large_cover (n : ℕ) (d : RootDecoration) :
    {c : FiniteChildren d.1 | forestLeafCount ⟨d.1,(d.2,c)⟩ = n} ⊆
      ⋃ I : BlackPort d.1, portSizeTest n d
        (fun k => n-redBit d.1 ≤ blackPorts d.1*k) I := by
  intro c hc
  obtain ⟨I,hI⟩ := exists_large_child n (⟨d.1,(d.2,c)⟩ : FiniteForestSeed) hc
  exact Set.mem_iUnion.mpr ⟨I,hc,hI⟩

theorem root_array_size_bound [IsProbabilityMeasure ordinaryChildLaw]
    (n : ℕ) (d : RootDecoration) (B : ℝ≥0∞)
    (hB : ∀ k, n-redBit d.1 ≤ blackPorts d.1*k → ordinaryLeafMass k ≤ B) :
    (Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw))
      {c : FiniteChildren d.1 | forestLeafCount ⟨d.1,(d.2,c)⟩ = n} ≤
      (blackPorts d.1 : ℝ≥0∞) * B := by
  calc
    _ ≤ (Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw))
        (⋃ I : BlackPort d.1, portSizeTest n d (fun k => n-redBit d.1 ≤ blackPorts d.1*k) I) :=
      measure_mono (size_event_subset_large_cover n d)
    _ ≤ ∑' I : BlackPort d.1,
        (Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw))
          (portSizeTest n d (fun k => n-redBit d.1 ≤ blackPorts d.1*k) I) := measure_iUnion_le _
    _ ≤ ∑' _ : BlackPort d.1, B := ENNReal.tsum_le_tsum
      (fun I => portSizeTest_bound n d _ I B hB)
    _ = _ := by simp [tsum_fintype,blackPorts,Nat.card_eq_fintype_card]

theorem attachOrdinaryChildren_size_bound [IsProbabilityMeasure ordinaryChildLaw]
    (n : ℕ) (d : RootDecoration) (B : ℝ≥0∞)
    (hB : ∀ k, n-redBit d.1 ≤ blackPorts d.1*k → ordinaryLeafMass k ≤ B) :
    attachOrdinaryChildren d {f | forestLeafCount f = n} ≤ (blackPorts d.1 : ℝ≥0∞) * B := by
  have hm : Measurable (fun c : FiniteChildren d.1 => (⟨d.1,(d.2,c)⟩ : FiniteForestSeed)) :=
    (WP.V5.BC.measurable_sigma_inclusion d.1).comp (measurable_const.prodMk measurable_id)
  rw [attachOrdinaryChildren,Measure.map_apply hm (measurableSet_forestSize n)]
  exact root_array_size_bound n d B hB

theorem rootNormalizer_le_window_integral [IsProbabilityMeasure ordinaryChildLaw]
    (n : ℕ) (B : RootDecoration → ℝ≥0∞)
    (hB : ∀ d k, n-redBit d.1 ≤ blackPorts d.1*k → ordinaryLeafMass k ≤ B d) :
    rootNormalizer n ≤ ∫⁻ d, (blackPorts d.1 : ℝ≥0∞) * B d ∂rootDecorationQ := by
  rw [rootNormalizer,finiteForestLaw,Measure.bind_apply (measurableSet_forestSize n)
    measurable_attachOrdinaryChildren.aemeasurable]
  exact lintegral_mono (fun d => attachOrdinaryChildren_size_bound n d (B d) (hB d))

end WP.V5.Brownian.BC.RootEnvelope
