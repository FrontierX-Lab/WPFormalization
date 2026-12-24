import Mathlib.Topology.KrullDimension

/-! Actual topological Krull dimension on sober open and closed covers. -/
noncomputable section
open TopologicalSpace Topology Set Order
namespace WP.AlgebraicGeometry.CurveGenus

attribute [local instance] specializationOrder

variable {X : Type*} [TopologicalSpace X] [QuasiSober X] [T0Space X]

theorem sober_dimension_eq_order : topologicalKrullDim X = Order.krullDim X :=
  Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))

theorem sober_dimension_eq_iSup_coheight :
    topologicalKrullDim X = ⨆ x : X, (coheight x : WithBot ℕ∞) := by
  rw [sober_dimension_eq_order, Order.krullDim_eq_iSup_coheight]

/-- An actual open-embedding cover bounds dimension through the unchanged coheight. -/
theorem dimension_le_of_open_cover {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, QuasiSober (Y i)] [∀ i, T0Space (Y i)]
    (f : ∀ i, Y i → X) (hf : ∀ i, IsOpenEmbedding (f i))
    (hcover : ∀ x, ∃ i y, f i y = x) (n : ℕ)
    (hdim : ∀ i, topologicalKrullDim (Y i) ≤ n) : topologicalKrullDim X ≤ n := by
  rw [sober_dimension_eq_iSup_coheight]
  apply iSup_le
  intro x
  obtain ⟨i, y, rfl⟩ := hcover x
  rw [(hf i).coheight_eq]
  exact (coheight_le_krullDim y).trans ((sober_dimension_eq_order (X := Y i)).symm ▸ hdim i)

/-- A closed-embedding cover controls every actual three-point specialization
chain inside a single member, without assuming that the members are open. -/
theorem dimension_le_one_of_closed_cover {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, QuasiSober (Y i)] [∀ i, T0Space (Y i)]
    (f : ∀ i, Y i → X) (hf : ∀ i, IsClosedEmbedding (f i))
    (hcover : ∀ x, ∃ i y, f i y = x)
    (hdim : ∀ i, topologicalKrullDim (Y i) ≤ 1) : topologicalKrullDim X ≤ 1 := by
  classical
  rw [sober_dimension_eq_order, Order.krullDim_le_one_iff]
  intro y
  by_contra! h
  obtain ⟨x, hxy⟩ := not_isMin_iff.mp h.1
  obtain ⟨z, hyz⟩ := not_isMax_iff.mp h.2
  obtain ⟨i, z', hz'⟩ := hcover z
  have hz : z ∈ range (f i) := ⟨z', hz'⟩
  have hy : y ∈ range (f i) := hyz.le.mem_closed (hf i).isClosed_range hz
  have hx : x ∈ range (f i) := hxy.le.mem_closed (hf i).isClosed_range hy
  obtain ⟨y', hy'⟩ := hy
  obtain ⟨x', hx'⟩ := hx
  have reflect (a b : Y i) : f i a < f i b ↔ a < b := by
    change (f i b ⤳ f i a ∧ ¬f i a ⤳ f i b) ↔ (b ⤳ a ∧ ¬a ⤳ b)
    rw [(hf i).isEmbedding.isInducing.specializes_iff,
      (hf i).isEmbedding.isInducing.specializes_iff]
  have hxy' : x' < y' := (reflect x' y').mp (by simpa only [hx', hy'] using hxy)
  have hyz' : y' < z' := (reflect y' z').mp (by simpa only [hy', hz'] using hyz)
  have hd : Order.krullDim (Y i) ≤ 1 := (sober_dimension_eq_order (X := Y i)).symm ▸ hdim i
  rcases (Order.krullDim_le_one_iff.mp hd) y' with hmin | hmax
  · exact hxy'.not_ge (hmin hxy'.le)
  · exact hyz'.not_ge (hmax hyz'.le)

end WP.AlgebraicGeometry.CurveGenus
