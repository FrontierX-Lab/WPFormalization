import Papers.WP.Proof.Local.CutTree.ComponentConvexity
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity
import Papers.WP.Proof.Local.CoreCover.ConvexAxes
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRelativeChamberMarking
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallPermutation

/-! If a named cuff primitive belongs to an actual chamber subgroup, its
literal lifted geodesic is a wall of that very chamber. This identifies
the half-side required by relative peripheral marking. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.Geometry.HyperbolicModel.FiniteCut

variable (Γ : SurfaceGroup) {r : ℕ} (cut : Fin r → PSLAxis Γ)

/-- An actual named primitive in the exact chamber stabilizer has the
whole named geodesic in the boundary of that chamber. -/
theorem original_cut_wall_incident_of_primitive_mem_chamber
    (i : Fin r) (d : Deck Γ) (v : Vertex Γ cut)
    (h : d * (cut i).deck * d⁻¹ ∈ componentStabilizer Γ cut v) :
    (orderedLiftedWall Γ cut i d).val ⊆ frontier (componentRegion Γ cut v) := by
  let a := d*(cut i).deck*d⁻¹
  let L := orderedLiftedWall Γ cut i d
  let t (x : ℝ) : ℍ := (d : PSL2) • (cut i).axis x
  have hIso : Isometry t := (isometry_smul ℍ (d : PSL2)).comp (cut i).isometry
  have hA (x : ℝ) : (a : PSL2) • t x = t (x+(cut i).period) := by
    simp only [a,t,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,(cut i).translates]
  have hAxis : axisSet (a : PSL2) = L.val := by
    rw [axisSet_eq_range (a : PSL2) t hIso (cut i).period (cut i).period_pos hA]
    change range ((fun z : ℍ => (d : PSL2) • z) ∘ (cut i).axis) =
      (fun z : ℍ => (d : PSL2) • z) '' range (cut i).axis
    exact Set.range_comp _ _
  let U := componentRegion Γ cut v
  let C := closure U
  let K := (componentStabilizer Γ cut v).map (Deck Γ).subtype
  have hInv (g : K) (z : ℍ) (hz : z ∈ C) : (g : PSL2) • z ∈ C := by
    obtain ⟨b,hb,hgb⟩ := Subgroup.mem_map.mp g.property
    let B : ℍ ≃ₜ ℍ := Homeomorph.smul (α := ℍ) (b : PSL2)
    have hB : B '' U = U := (mem_componentStabilizer_iff_region Γ cut v b).mp hb
    have hC : B '' C = C := (B.image_closure U).trans (congrArg closure hB)
    rw [← hgb, ← hC]
    exact mem_image_of_mem B hz
  have hConv := geodesicallyConvex_of_klein_convex C (closure_component_klein_convex Γ cut v)
  have hAx : IsAxial (a : PSL2) := ⟨t,hIso,(cut i).period,(cut i).period_pos,hA⟩
  have hMem : (a : PSL2) ∈ K := Subgroup.mem_map.mpr ⟨a,h,rfl⟩
  have hIn : L.val ⊆ C := by
    rw [← hAxis]
    exact axisSet_subset_invariant_convex K C isClosed_closure hConv
      ((componentRegion_nonempty Γ cut v).mono subset_closure) hInv _ hMem hAx
  intro z hz
  rw [frontier,(componentRegion_isOpen Γ cut v).interior_eq]
  refine ⟨hIn hz,fun hU => ?_⟩
  exact ((mem_cutOpen_iff_wallValue Γ cut z).mp hU.1 L) ((wallValue_eq_zero_iff Γ cut L z).mpr hz)

/-- The literal peripheral of an actual axial half-side is fixed up to
conjugation inside the actual chamber, including the signed reference word. -/
theorem originalRelativeChamberMarking_axial_in_chamber
    (f : MulAut (Deck Γ)) (E : Vertex Γ cut ≃ Vertex Γ cut)
    (hE : ∀ (g : Deck Γ) (v : Vertex Γ cut), E (g • v) = f g • E v)
    (δ : Fin r → Deck Γ) (v : Vertex Γ cut) (e : Deck Γ) (he : E v = e • v)
    (hWord : ∀ i, f (cut i).deck = δ i * (cut i).deck * (δ i)⁻¹)
    (hSide : ∀ i d, (orderedLiftedWall Γ cut i d).val ⊆ frontier (componentRegion Γ cut v) →
      E v = (f d * δ i * d⁻¹) • v)
    (p : componentStabilizer Γ cut v) (i : Fin r)
    (hP : pslConjugateOrInverse (cut i).deck p.val) :
    ∃ c : componentStabilizer Γ cut v,
      originalRelativeChamberMarking Γ cut f E hE v e he p = c*p*c⁻¹ := by
  obtain ⟨d,hP | hP⟩ := hP
  · have hMem : d*(cut i).deck*d⁻¹ ∈ componentStabilizer Γ cut v := hP ▸ p.property
    apply originalRelativeChamberMarking_peripheral_in_chamber Γ cut f E hE v e he p (f d*δ i*d⁻¹)
    · rw [hP,map_mul,map_mul,map_inv,hWord]
      group
    · exact hSide i d (original_cut_wall_incident_of_primitive_mem_chamber Γ cut i d v hMem)
  · have hInv : p.val⁻¹ = d*(cut i).deck*d⁻¹ := by rw [hP]; group
    have hMem : d*(cut i).deck*d⁻¹ ∈ componentStabilizer Γ cut v :=
      hInv ▸ (componentStabilizer Γ cut v).inv_mem p.property
    apply originalRelativeChamberMarking_peripheral_in_chamber Γ cut f E hE v e he p (f d*δ i*d⁻¹)
    · rw [hP,map_mul,map_mul,map_inv,map_inv,hWord]
      group
    · exact hSide i d (original_cut_wall_incident_of_primitive_mem_chamber Γ cut i d v hMem)

end WP.V5.Local.CutTree
