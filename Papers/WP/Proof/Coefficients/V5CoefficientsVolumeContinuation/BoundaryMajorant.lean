import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.PositiveVolumes
import Papers.WP.Proof.Volumes.ClosedVolumePositivity
import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume.Continuation
open Set Filter WP.External WP.Task2.CoefficientsWindows WP.BoundaryConvolution
open scoped Topology

lemma boundary_model_ratio_interval (P : PsiTheory) (g n : ℕ) (hs : Stable g n)
    (hn : 1≤n) (L : Fin n→ℝ) :
    1≤boundaryVolumeModel P g n L/volumeModel P g n ∧
    boundaryVolumeModel P g n L/volumeModel P g n≤∏ i,boundaryFactor 0 (L i) := by
  classical
  let z : Fin n→ℕ := fun _ => 0
  have hz : z∈degreeTuples g n := (mem_degreeTuples_iff g n z).mpr (by simp [z])
  have hp (d : Fin n→ℕ) : 0≤profile P g (List.ofFn d) 0 ∧ profile P g (List.ofFn d) 0≤1 :=
    (profile_monotone P g (List.ofFn d) (by simpa only [List.length_ofFn] using hs) 0
      (by simpa only [List.length_ofFn] using (show 0<n by omega)) 0 ⟨le_rfl,y₀_pos.le⟩).2
  rw [boundaryVolumeModel_div_eq_profile_sum]
  constructor
  · have hh := Finset.single_le_sum
      (fun d _ => mul_nonneg (hp d).1 (boundaryDegreeWeight_nonneg n L d)) hz
    have hprof : profile P g (List.ofFn z) 0=1 := by
      rw [show List.ofFn z=List.replicate n 0 from List.ofFn_const n 0]
      exact profile_replicate_zero P g n hn hs 0 ⟨le_rfl,y₀_pos.le⟩
    simpa only [hprof,boundaryDegreeWeight,z,pow_zero,Nat.mul_zero,zero_add,Nat.factorial_one,
      Nat.cast_one,mul_one,div_one,Finset.prod_const_one,one_mul] using hh
  · calc
      _≤∑ d∈degreeTuples g n,boundaryDegreeWeight n L d := Finset.sum_le_sum
        (fun d _ => mul_le_of_le_one_left (boundaryDegreeWeight_nonneg n L d) (hp d).2)
      _≤∑' d,boundaryDegreeWeight n L d := (boundaryDegreeWeight_summable n L).sum_le_tsum _
        (fun d _ => boundaryDegreeWeight_nonneg n L d)
      _=_ := boundaryDegreeWeight_tsum n L

lemma geometric_boundary_majorant_nonempty (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hs : Stable g n) (hn : 1≤n) (L : Fin n→ℝ) (hL : ∀ i,0≤L i) :
    1≤wpVolume G g n L/cuspVolume G g n ∧
    wpVolume G g n L/cuspVolume G g n≤∏ i,(if L i=0 then 1 else Real.sinh (L i/2)/(L i/2)) ∧
    wpVolume G g n L/cuspVolume G g n≤Real.exp ((∑ i,L i)/2) := by
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G g n L hs hL,
    Geometry.cuspVolume_eq_volumeModel P G g n hs]
  have hh := boundary_model_ratio_interval P g n hs hn L
  have he : (∏ i,boundaryFactor 0 (L i))=∏ i,(if L i=0 then 1 else Real.sinh (L i/2)/(L i/2)) := by
    apply Finset.prod_congr rfl
    intro i _
    exact (boundary_factor_endpoints (L i)).1
  exact ⟨hh.1,by simpa only [←he] using hh.2,hh.2.trans (boundaryFactor_zero_product_le_exp n L hL)⟩

theorem geometric_boundary_majorant_proof (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g n : ℕ) (hs : Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0≤L i) :
    1 ≤ wpVolume G g n L/cuspVolume G g n ∧
    wpVolume G g n L/cuspVolume G g n ≤
      ∏ i, (if L i=0 then 1 else Real.sinh (L i/2)/(L i/2)) ∧
    wpVolume G g n L/cuspVolume G g n ≤ Real.exp ((∑ i, L i)/2) := by
  by_cases hn : n=0
  · subst n
    have hg : 2≤g := by unfold Stable at hs;omega
    have hpos : 0<cuspVolume G g 0 := by
      rw [Geometry.cuspVolume_eq_volumeModel P G g 0 hs]
      exact WP.V5.Stage1.ShortTight.volumeModel_closed_pos P g hg
    have he : wpVolume G g 0 L=cuspVolume G g 0 := by
      unfold cuspVolume
      congr 1
      exact Subsingleton.elim _ _
    rw [he,div_self hpos.ne']
    simp
  · exact geometric_boundary_majorant_nonempty P G g n hs (by omega) L hL

end WP.V5.CoefficientsVolume.Continuation
