import Papers.WP.Proof.Coefficients.V5CapFunctional.Product
import Papers.WP.Proof.Coefficients.V5PlanarCapSeries.ZeroAndBound
import Papers.WP.Proof.Marked.ExternalBoundaryPermutation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
universe u v
namespace WP.V5.Stage1.CapFunctional
open Set WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph WP.V5.CoefficientsVolume.PlanarCap

/-- Explicit first/last SINGLE-slot relabel at the scalar length-vector
level. This is not a native surface/end or FN measure identification. -/
theorem cap_lengths_first_last (j : ℕ) (L : ℝ) :
    capLengths j L ∘ Equiv.swap (0 : Fin (j+3)) ⟨j+2,by omega⟩=
      extendBoundaryLengths (j+3) (fun _ : Fin 1 => L) := by
  funext i
  by_cases hi : i=0
  · subst i
    simp [capLengths,extendBoundaryLengths]
  by_cases hl : i=⟨j+2,by omega⟩
  · subst i
    simp [capLengths,extendBoundaryLengths]
  have hv0 : i.val≠0 := by intro h;apply hi;exact Fin.ext h
  have hvl : i.val≠j+2 := by intro h;apply hl;exact Fin.ext h
  have hnot : ¬i.val<1 := by omega
  simp [Equiv.swap_apply_def,hi,hl,capLengths,hvl,extendBoundaryLengths,hnot]

/-- SAME-G scalar volume equality uses the PROVED ordinary finite WP
polynomial permutation formula. No native boundary-moduli isomorphism is
inferred from this numerical equality. -/
theorem actual_cap_volume_first_last (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (j : ℕ) (L : ℝ) (hL : 0≤L) :
    wpVolume G 0 (j+3) (extendBoundaryLengths (j+3) (fun _ : Fin 1 => L))=
      wpVolume G 0 (j+3) (capLengths j L) := by
  have hs : Stable 0 (j+3) := by unfold Stable;omega
  have hf : ∀ i, 0≤extendBoundaryLengths (j+3) (fun _ : Fin 1 => L) i := by
    intro i
    unfold extendBoundaryLengths
    split_ifs <;> positivity
  have hl : ∀ i, 0≤capLengths j L i := by intro i;unfold capLengths;split_ifs <;>positivity
  rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G 0 (j+3) _ hs hf,
    WP.Geometry.wpVolume_eq_boundaryVolumeModel P G 0 (j+3) _ hs hl,
    ←cap_lengths_first_last j L]
  exact boundaryVolumeModel_equiv P 0 (j+3) (capLengths j L) _

theorem first_boundary_cap_coefficient (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L : ℝ) (hL : 0≤L) (j : ℕ) :
    boundaryCoefficient P G 0 1 (fun _ => L) (j+2)=capCoefficient P G L j := by
  have hs : Stable 0 (1+(j+2)) := by unfold Stable;omega
  have hd : dimension 0 (j+3)=j := by unfold dimension;omega
  unfold boundaryCoefficient capCoefficient
  rw [ite_eq_left hs,show 1+(j+2)=j+3 by omega,hd,actual_cap_volume_first_last P G j L hL]

theorem first_boundary_low_coefficients (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L : ℝ) (k : ℕ) (hk : k<2) : boundaryCoefficient P G 0 1 (fun _ => L) k=0 := by
  have hs : ¬Stable 0 (1+k) := by unfold Stable;omega
  simp only [boundaryCoefficient,ite_eq_right hs]

/-- Literal actual single-boundary EGF equals the paper's K_x(L), with
the two unstable coefficients zero and exact P^j/(j+2)! normalization. -/
theorem actual_single_cap_is_planar (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L : ℝ) (hL : 0≤L) (x : ℝ) (hx : x∈Ico (0 : ℝ) xCritical) :
    singleBoundaryValue P G 0 1 (fun _ => L) x=(planarCapSeries P G L x).re := by
  have hh := (hasSum_nat_add_iff' 2).mpr
    (single_boundary_hasSum P G 0 1 (by omega) (fun _ => L) (fun _ => hL) x hx)
  have h0 := first_boundary_low_coefficients P G L 0 (by omega)
  have h1 := first_boundary_low_coefficients P G L 1 (by omega)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h0,h1,zero_mul,add_zero,sub_zero,
    first_boundary_cap_coefficient P G L hL] at hh
  exact hh.unique (cap_real_hasSum P G L x hL hx)

/-- General one-slot presentation: its unique physical coordinate is kept
explicit. The equality is numerical and introduces no end/source transport. -/
theorem actual_one_slot_cap_is_planar (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (p : ℕ) (hp : p=1) (L : Fin p → ℝ) (hL : ∀ i, 0≤L i)
    (x : ℝ) (hx : x∈Ico (0 : ℝ) xCritical) :
    singleBoundaryValue P G 0 p L x=(planarCapSeries P G (L ⟨0,by omega⟩) x).re := by
  subst p
  have he : L=(fun _ => L 0) := by funext i;exact congrArg L (Subsingleton.elim i 0)
  rw [he]
  exact actual_single_cap_is_planar P G (L 0) (hL 0) x hx

/-- The actual degree-one cap product in the original leading model is
EXACTLY a product of the paper's literal K_x values. Empty caps included. -/
theorem actual_cap_product_is_planar (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, p i=1) (L : ∀ i, Fin (p i) → ℝ)
    (hL : ∀ i t, 0≤L i t) (x : ℝ) (hx : x∈Ico (0 : ℝ) xCritical) :
    capProductValue P G b p L x=∏ i, (planarCapSeries P G (L i ⟨0,by rw [hp i];omega⟩) x).re := by
  rw [actual_cap_value_product P G b p (fun i => by rw [hp i]) L hL x hx]
  apply Finset.prod_congr rfl
  intro i _
  exact actual_one_slot_cap_is_planar P G (p i) (hp i) (L i) (hL i) x hx

end WP.V5.Stage1.CapFunctional
