import Papers.WP.Proof.Geometry.ActualCuspCutoff.ReferenceTriangle
import Papers.WP.Proof.Geometry.ActualCuspCutoff.EffectiveResistance

/-! Assemble the reference triangle interpolation of Appendix N.3 Step 4
on the original finite triangle/edge/vertex incidence. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set MeasureTheory
open scoped Classical BigOperators ENNReal

namespace WP.V5.Spectral.PlanarCutoffs

universe u v

variable {V : Type u} {I : Type v}

def triangleEdges (verts : Fin 3 → V) : Fin 3 → Sym2 V :=
  ![s(verts 0,verts 1),s(verts 1,verts 2),s(verts 2,verts 0)]

/-- The actual support count uses only triangles incident to (B). -/
def trianglesMeeting (verts : I → Fin 3 → V) [Fintype I] (B : Finset V) : Finset I :=
  Finset.univ.filter (fun i => ∃ j : Fin 3, verts i j ∈ B)

theorem triangles_meeting_card [Fintype I] (verts : I → Fin 3 → V) (B : Finset V) (D : ℕ)
    (hdeg : ∀ v, ((Finset.univ : Finset I).filter (fun i => ∃ j : Fin 3, verts i j = v)).card ≤ D) :
    (trianglesMeeting verts B).card ≤ D*B.card := by
  let incident (v : V) := (Finset.univ : Finset I).filter (fun i => ∃ j : Fin 3, verts i j = v)
  have hsub : trianglesMeeting verts B ⊆ B.biUnion incident := by
    intro i hi
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_biUnion.mpr ⟨verts i j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,rfl⟩⟩
  calc
    _ ≤ (B.biUnion incident).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ B, (incident v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ B, D := Finset.sum_le_sum (fun v _ => hdeg v)
    _ = _ := by simp [Finset.sum_const,mul_comm]

/-- The actual face interpolant is zero on every triangle with no
vertex in the original supported set. -/
theorem affine_face_zero_outside_support [Fintype I] (verts : I → Fin 3 → V)
    (B : Finset V) (f : V → ℝ) (hf : ∀ v ∉ B,f v = 0) (i : I)
    (hi : i ∉ trianglesMeeting verts B) (p : ℝ × ℝ) :
    affineTriangleCutoff (f (verts i 0)) (f (verts i 1)) (f (verts i 2)) p = 0 := by
  have h (j : Fin 3) : f (verts i j) = 0 :=
    hf _ fun hb => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hb⟩)
  rw [h 0,h 1,h 2,affine_triangle_cutoff_constant]

variable [Fintype V] [Fintype I]

/-- Count each genuine triangle edge with its original face-incidence
multiplicity, at most two for the closed triangulated surface. -/
theorem triangle_edge_energy_le (G : SimpleGraph V) (verts : I → Fin 3 → V)
    (hE : ∀ i j, triangleEdges (verts i) j ∈ G.edgeFinset)
    (hM : ∀ e ∈ G.edgeFinset, ((Finset.univ : Finset (I × Fin 3)).filter
      (fun ij => triangleEdges (verts ij.1) ij.2 = e)).card ≤ 2) (f : V → ℝ) :
    (∑ i : I, ∑ j : Fin 3, edgeEnergy f (triangleEdges (verts i) j)) ≤ 2 * graphEnergy G f := by
  let edge (ij : I × Fin 3) := triangleEdges (verts ij.1) ij.2
  let energy := edgeEnergy f
  have hd : ∀ ij ∈ (Finset.univ : Finset (I × Fin 3)), edge ij ∈ G.edgeFinset :=
    fun ij _ => hE ij.1 ij.2
  calc
    _ = ∑ ij : I × Fin 3, energy (edge ij) := (Fintype.sum_prod_type _).symm
    _ = ∑ e ∈ G.edgeFinset, ∑ _ij ∈ (Finset.univ : Finset (I × Fin 3)).filter
        (fun ij => edge ij = e), energy e :=
      (Finset.sum_fiberwise_of_maps_to' hd energy).symm
    _ ≤ ∑ e ∈ G.edgeFinset, 2*energy e := by
      apply Finset.sum_le_sum
      intro e he
      have hcount : (((Finset.univ : Finset (I × Fin 3)).filter
          (fun ij => edge ij = e)).card:ℝ) ≤ 2 := by exact_mod_cast hM e he
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (edge_energy_nonneg _ _)
    _ = _ := (Finset.mul_sum ..).symm

/-- Literal sum of the exact reference energies of the affine faces. -/
def referenceFaceEnergy (verts : I → Fin 3 → V) (f : V → ℝ) : ℝ≥0∞ :=
  ∑ i : I, ∫⁻ p in referenceTriangle, ENNReal.ofReal
    ((fderiv ℝ (affineTriangleCutoff (f (verts i 0)) (f (verts i 1)) (f (verts i 2))) p (1,0))^2 +
      (fderiv ℝ (affineTriangleCutoff (f (verts i 0)) (f (verts i 1)) (f (verts i 2))) p (0,1))^2)

theorem affine_faces_energy_le (G : SimpleGraph V) (verts : I → Fin 3 → V)
    (hE : ∀ i j, triangleEdges (verts i) j ∈ G.edgeFinset)
    (hM : ∀ e ∈ G.edgeFinset, ((Finset.univ : Finset (I × Fin 3)).filter
      (fun ij => triangleEdges (verts ij.1) ij.2 = e)).card ≤ 2) (f : V → ℝ) :
    referenceFaceEnergy verts f ≤ ENNReal.ofReal ((Real.sqrt 3/3)*graphEnergy G f) := by
  unfold referenceFaceEnergy
  simp_rw [affine_triangle_cutoff_energy]
  have hterm (i : I) : (f (verts i 0)-f (verts i 1))^2+(f (verts i 1)-f (verts i 2))^2+
      (f (verts i 2)-f (verts i 0))^2 =
        ∑ j : Fin 3, edgeEnergy f (triangleEdges (verts i) j) := by
    rw [Fin.sum_univ_three]
    rfl
  simp_rw [hterm]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => edge_energy_nonneg _ _)),
    ←Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (Real.sqrt 3/6)*(2*graphEnergy G f) :=
      mul_le_mul_of_nonneg_left (triangle_edge_energy_le G verts hE hM f) (by positivity)
    _ = _ := by ring

/-- The deterministic discrete and reference-affine part of the cutoff
proof, with the logarithmic energy, linear triangle support, and required
plateau on all faces whose vertices lie within the fixed graph ball. -/
theorem resistance_reference_triangle_cutoff (m D : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u ≥ u₀, ∀ (G : SimpleGraph V) (root : V) (B : Finset V)
      (verts : I → Fin 3 → V),
    (∀ i j, triangleEdges (verts i) j ∈ G.edgeFinset) →
    (∀ e ∈ G.edgeFinset, ((Finset.univ : Finset (I × Fin 3)).filter
      (fun ij => triangleEdges (verts ij.1) ij.2 = e)).card ≤ 2) →
    (∀ v, ((Finset.univ : Finset I).filter (fun i => ∃ j : Fin 3, verts i j = v)).card ≤ D) →
    ENNReal.ofReal (c*Real.log u) ≤ effectiveResistance G root B →
    ∃ f : V → ℝ, (∀ i : I, ∀ p ∈ referenceTriangle,
      affineTriangleCutoff (f (verts i 0)) (f (verts i 1)) (f (verts i 2)) p ∈ Icc (0:ℝ) 1) ∧
    (∀ i ∉ trianglesMeeting verts B, ∀ p,
      affineTriangleCutoff (f (verts i 0)) (f (verts i 1)) (f (verts i 2)) p = 0) ∧
    (∀ i : I, (∀ j, G.edist root (verts i j) ≤ m) → ∀ p,
      affineTriangleCutoff (f (verts i 0)) (f (verts i 1)) (f (verts i 2)) p = 1) ∧
    (trianglesMeeting verts B).card ≤ D*B.card ∧
    referenceFaceEnergy verts f ≤ ENNReal.ofReal ((Real.sqrt 3/3)*(4/c)/Real.log u) := by
  obtain ⟨u₀,hu₀,h⟩ := resistance_graph_plateau (V:=V) m c hc
  refine ⟨u₀,hu₀,?_⟩
  intro u hu G root B verts hE hM hD hR
  obtain ⟨f,hf,hfB,hfm,hfE⟩ := h u hu G root B hR
  refine ⟨f,?_,?_,?_,triangles_meeting_card verts B D hD,
    (affine_faces_energy_le G verts hE hM f).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · intro i p hp
    exact affine_triangle_cutoff_range (hf (verts i 0)) (hf (verts i 1)) (hf (verts i 2)) p hp
  · intro i hi p
    exact affine_face_zero_outside_support verts B f hfB i hi p
  · intro i hi p
    simp only [hfm _ (hi 0),hfm _ (hi 1),hfm _ (hi 2),affine_triangle_cutoff_constant]
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hfE (by positivity)

end WP.V5.Spectral.PlanarCutoffs
