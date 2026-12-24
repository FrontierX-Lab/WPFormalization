import Papers.WP.Proof.Geometry.ActualCuspCutoff.TriangleChain
import Papers.WP.Proof.Geometry.ActualCuspCutoff.FinitePacking

/-! The actual finite face chain in a metric ball has a uniform graph
radius from the triangle lower-area bound and the enclosing ball area. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Set Metric MeasureTheory SimpleGraph
open scoped Classical ENNReal

namespace WP.V5.Spectral.PlanarCutoffs

variable {X V I : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [Fintype I]

/-- The local graph radius bound from the bounded-geometry
triangulation argument in N.1. The number of touched triangles is
derived from disjoint original cell interiors inside the enclosing ball. -/
theorem graph_radius_of_geometric_face_packing
    (G : SimpleGraph V) (face cell : I → Set X) (verts : I → Fin 3 → V)
    (hClosed : ∀ i, IsClosed (face i))
    (hAdj : ∀ i a b, a ≠ b → G.Adj (verts i a) (verts i b))
    (hMeet : ∀ i j, (face i ∩ face j).Nonempty → ∃ a b, verts i a = verts j b)
    (hCell : ∀ i, cell i ⊆ face i)
    (hmeas : ∀ i, MeasurableSet (cell i))
    (hdis : Pairwise (fun i j => Disjoint (cell i) (cell j)))
    (μ : Measure X) (a D : ℝ) (ha : 0 < a)
    (hArea : ∀ i, ENNReal.ofReal a ≤ μ (cell i))
    (hDiam : ∀ i, ∀ p ∈ face i, ∀ q ∈ face i, dist p q ≤ D)
    (o : X) (R : ℝ) (m : ℕ)
    (hBall : μ (ball o (R+D)) ≤ (m:ℝ≥0∞)*ENNReal.ofReal a)
    (S : Set X) (hS : IsPreconnected S) (hCover : S ⊆ ⋃ i, face i)
    (hR : S ⊆ ball o R) (i₀ : I) (hi₀ : (S ∩ face i₀).Nonempty) (j₀ : Fin 3) :
    ∀ i, (S ∩ face i).Nonempty → ∀ j : Fin 3, G.edist (verts i₀ j₀) (verts i j) ≤ (3*m:ℕ) := by
  let A := (Finset.univ : Finset I).filter (fun i => (S ∩ face i).Nonempty)
  have hSub (i : A) : cell i ⊆ ball o (R+D) := by
    intro q hq
    obtain ⟨p,hp,hpi⟩ := (Finset.mem_filter.mp i.property).2
    have hpR : dist p o < R := hR hp
    have hqp := hDiam i q (hCell i hq) p hpi
    have hqo := dist_triangle q p o
    change dist q o < R+D
    linarith
  have hc := finite_disjoint_cell_count μ (fun i : A => cell i) (ball o (R+D)) a
    (fun i => hmeas i) (fun i j hij => hdis (fun h => hij (Subtype.ext h))) hSub (fun i => hArea i)
  rw [Fintype.card_coe] at hc
  have hFin : (m:ℝ≥0∞)*ENNReal.ofReal a ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) ENNReal.ofReal_ne_top
  have hCard := ENNReal.toReal_mono hFin (hc.trans hBall)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal ha.le] at hCard
  have hA : A.card ≤ m := by exact_mod_cast le_of_mul_le_mul_right hCard ha
  intro i hi j
  apply (graph_radius_of_connected_face_chain G face verts hClosed hAdj hMeet S hS hCover i₀ hi₀ j₀ i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) j).trans
  have hm : 3*A.card ≤ 3*m := Nat.mul_le_mul_left 3 hA
  exact_mod_cast hm

end WP.V5.Spectral.PlanarCutoffs
