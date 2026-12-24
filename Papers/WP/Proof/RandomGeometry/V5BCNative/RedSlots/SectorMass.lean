import Papers.WP.Proof.RandomGeometry.V5BCNative.RedSlots.RedRank

/-! Equidistribution of literal planar red-leaf rank sectors under the SAME
proved native cyclic map. No full coordinate period or normalization is
assumed. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.RedSlots
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot

def redDegreeSet (K : ℕ) : Set RootBlobSeed :=
  {d | blackPorts d.1=K ∧ redBit d.1=1}

def blackRootRedSet (K : ℕ) : Set RootBlobSeed :=
  {d | blackPorts d.1=K ∧ redBit d.1=1 ∧ ¬ RootPortRed d.1}

theorem measurableSet_redDegreeSet (K : ℕ) : MeasurableSet (redDegreeSet K) :=
  measurableSet_shapeEvent (fun p => blackPorts p=K ∧ redBit p=1)

theorem measurableSet_blackRootRedSet (K : ℕ) : MeasurableSet (blackRootRedSet K) :=
  measurableSet_shapeEvent (fun p => blackPorts p=K ∧ redBit p=1 ∧ ¬ RootPortRed p)

theorem redDegreeSet_eq_iUnion (K : ℕ) :
    redDegreeSet K = ⋃ i : Fin (K+1), redSector K i.val := by
  ext d
  simp only [redDegreeSet,redSector,mem_iUnion,mem_setOf_eq]
  constructor
  · rintro ⟨hK,hred⟩
    have hrank := redRank_le_blackPorts d.1 hred
    exact ⟨⟨redRank d.1,by omega⟩,hK,hred,rfl⟩
  · rintro ⟨i,hK,hred,_⟩
    exact ⟨hK,hred⟩

theorem blackRootRedSet_eq_iUnion (K : ℕ) :
    blackRootRedSet K = ⋃ i : Fin K, redSector K (i.val+1) := by
  ext d
  simp only [blackRootRedSet,redSector,mem_iUnion,mem_setOf_eq]
  constructor
  · rintro ⟨hK,hred,hblack⟩
    have hzero : redRank d.1 ≠ 0 := fun h => hblack ((redRank_eq_zero_iff d.1 hred).mp h)
    have hrank := redRank_le_blackPorts d.1 hred
    refine ⟨⟨redRank d.1-1,by omega⟩,hK,hred,?_⟩
    dsimp
    omega
  · rintro ⟨i,hK,hred,hrank⟩
    refine ⟨hK,hred,?_⟩
    intro hroot
    have hz := (redRank_eq_zero_iff d.1 hred).mpr hroot
    omega

theorem redSector_disjoint (K i j : ℕ) (hij : i ≠ j) : Disjoint (redSector K i) (redSector K j) := by
  rw [Set.disjoint_left]
  intro d hi hj
  exact hij (hi.2.2.symm.trans hj.2.2)

theorem measure_red_sector_adjacent (μ : Measure RootBlobSeed)
    (hmap : μ.map successorRootBlob = μ) (K i : ℕ) (hi : i < K) :
    μ (redSector K i) = μ (redSector K (i+1)) := by
  calc
    _ = (μ.map successorRootBlob) (redSector K i) :=
      (congrArg (fun ν : Measure RootBlobSeed => ν (redSector K i)) hmap).symm
    _ = μ (successorRootBlob ⁻¹' redSector K i) :=
      Measure.map_apply measurable_successorRootBlob (measurableSet_redSector K i)
    _ = _ := congrArg μ (successor_redSector_preimage K i hi)

theorem measure_red_sector_zero (μ : Measure RootBlobSeed)
    (hmap : μ.map successorRootBlob = μ) (K : ℕ) :
    ∀ i, i ≤ K → μ (redSector K i) = μ (redSector K 0) := by
  intro i
  induction i with
  | zero => intro hi; rfl
  | succ i ih =>
    intro hi
    exact (measure_red_sector_adjacent μ hmap K i (by omega)).symm.trans (ih (by omega))

theorem measure_red_degree (μ : Measure RootBlobSeed)
    (hmap : μ.map successorRootBlob = μ) (K : ℕ) :
    μ (redDegreeSet K) = ((K+1 : ℕ) : ℝ≥0∞) * μ (redSector K 0) := by
  rw [redDegreeSet_eq_iUnion]
  calc
    _ = ∑' i : Fin (K+1), μ (redSector K i.val) := by
      apply measure_iUnion
      · intro i j hij
        exact redSector_disjoint K i.val j.val (fun h => hij (Fin.ext h))
      · intro i
        exact measurableSet_redSector K i.val
    _ = ∑' _ : Fin (K+1), μ (redSector K 0) :=
      tsum_congr (fun i => measure_red_sector_zero μ hmap K i.val (by omega))
    _ = _ := by simp [tsum_fintype,nsmul_eq_mul]

theorem measure_black_root_red (μ : Measure RootBlobSeed)
    (hmap : μ.map successorRootBlob = μ) (K : ℕ) :
    μ (blackRootRedSet K) = (K : ℝ≥0∞) * μ (redSector K 0) := by
  rw [blackRootRedSet_eq_iUnion]
  calc
    _ = ∑' i : Fin K, μ (redSector K (i.val+1)) := by
      apply measure_iUnion
      · intro i j hij
        exact redSector_disjoint K (i.val+1) (j.val+1)
          (fun h => hij (Fin.ext (Nat.succ.inj h)))
      · intro i
        exact measurableSet_redSector K (i.val+1)
    _ = ∑' _ : Fin K, μ (redSector K 0) :=
      tsum_congr (fun i => measure_red_sector_zero μ hmap K (i.val+1) (by omega))
    _ = _ := by simp [tsum_fintype,nsmul_eq_mul]

end WP.V5.Brownian.BC.RedSlots
