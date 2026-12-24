import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.OrderedDipole
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.SourceIntegral
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PositiveComplete
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PlanarComplete
import Papers.WP.Proof.RandomGeometry.PrimitiveSeparatingLabels

noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical WP.RandomGeometry

/-- Literal volume/simplex weight of ONE complete labelled two-side allocation. -/
def allocationIntegralTerm (P : PsiTheory) (g n i j r a : ℕ) (u : ℝ) : ℝ :=
  volumeModel P i (a+r)*volumeModel P j (n-a+r)/volumeModel P g n *
    Real.exp (2*Real.pi*u*(2*i+a+r-2:ℕ)) *
      (2*Real.pi*u*(2*i+a+r-2:ℕ))^(2*r)/
        ((r.factorial:ℝ)*((2*r).factorial:ℝ))

lemma allocationIntegralTerm_nonneg (P : PsiTheory) (g n i j r a : ℕ)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (u : ℝ) :
    0 ≤ allocationIntegralTerm P g n i j r a u := by
  have h1:=volumeModel_nonneg_nonempty P i (a+r) (by omega)
  have h2:=volumeModel_nonneg_nonempty P j (n-a+r) (by omega)
  have h3:=volumeModel_nonneg_nonempty P g n hn
  unfold allocationIntegralTerm
  rw [pow_mul]
  exact div_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg h1 h2) h3)
    (Real.exp_pos _).le) (pow_nonneg (sq_nonneg _) _)) (by positivity)

lemma dipole_volume_product {n r : ℕ} (P : PsiTheory) {D : MulticurveCutData n r}
    (R : (dipoleSkeleton r).Realization D) :
    cutCuspVolume P D = volumeModel P (R.genus 0) (cutCuspHistogram R.cusps 0+r)*
      volumeModel P (R.genus 1) (n-cutCuspHistogram R.cusps 0+r) := by
  have hs:=cutCuspHistogram_sum R.cusps
  rw [Fin.sum_univ_two] at hs
  have h1 : cutCuspHistogram R.cusps 1=n-cutCuspHistogram R.cusps 0 := by omega
  unfold cutCuspVolume
  have he (c : Fin D.components) :
      volumeModel P (D.genus c) (D.boundaryCount c)=
      volumeModel P (R.genus (R.vertices c)) (cutCuspHistogram R.cusps (R.vertices c)+r) := by
    have hg:=R.isomorphism.genus_eq c
    have hb:=R.isomorphism.boundaryCount_eq c
    change R.genus (R.vertices c)=D.genus c at hg
    change D.boundaryCount c=((dipoleSkeleton r).cutData R.genus R.cusps).boundaryCount (R.vertices c) at hb
    rw [dipole_boundaryCount] at hb
    rw [←hg,hb]
  simp_rw [he]
  calc
    _ = ∏c:Fin 2,volumeModel P (R.genus c) (cutCuspHistogram R.cusps c+r) :=
      Equiv.prod_comp R.vertices (fun c => volumeModel P (R.genus c) (cutCuspHistogram R.cusps c+r))
    _ = _ := by rw [Fin.prod_univ_two,h1]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

def orbitFirstComplexity {g n r : ℕ} (hr : 0 < r) (o : TwoSideOrbit T g n r) : ℕ :=
  complexity ((orderedOrbitRealization T hr o).genus 0)
    (cutCuspHistogram (orderedOrbitRealization T hr o).cusps 0+r)

lemma orbitFirstComplexity_eq {g n r : ℕ} (hr : 0 < r) (o : TwoSideOrbit T g n r) :
    orbitFirstComplexity T hr o =
      2*(twoSideAllocation T hr o).1.val+cutCuspHistogram (twoSideAllocation T hr o).2 0+r-2 := by
  dsimp [orbitFirstComplexity,complexity,twoSideAllocation]
  omega

lemma orbit_allocations_stable {g n r : ℕ} (hr : 0 < r) (o : TwoSideOrbit T g n r) :
    Stable ((orderedOrbitRealization T hr o).genus 0)
      (cutCuspHistogram (orderedOrbitRealization T hr o).cusps 0+r) := by
  have h:=(orderedOrbitRealization T hr o).stable (T.cut_stable o.val) 0
  simpa only [dipole_boundaryCount] using h

/-- The original simplex weight in terms of the two ordered cusp allocations. -/
theorem twoSide_simplex_bound_eq_allocation {g n r : ℕ}
    (hg : 3 ≤ g) (hn : 1 ≤ n) (hr : 0 < r) (o : TwoSideOrbit T g n r)
    (u : ℝ) :
    let L := 2*Real.pi*u*orbitFirstComplexity T hr o
    (r.factorial:ℝ≥0∞)⁻¹ * (ENNReal.ofReal (volumeModel P g n))⁻¹ *
      ENNReal.ofReal (cutCuspVolume P (T.cut o.val)*Real.exp L*L^(2*r)/((2*r).factorial:ℝ)) =
    ENNReal.ofReal (allocationIntegralTerm P g n
      (twoSideAllocation T hr o).1.val (g+1-r-(twoSideAllocation T hr o).1.val) r
      (cutCuspHistogram (twoSideAllocation T hr o).2 0) u) := by
  dsimp only
  let R:=orderedOrbitRealization T hr o
  have he:=orderedOrbit_euler T hr o
  have hj : R.genus 1=g+1-r-R.genus 0 := by dsimp [R];omega
  have hV : 0 < volumeModel P g n := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable;omega)]
    exact WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n (by unfold Stable;omega) hn
  have hfac : (0:ℝ) < r.factorial := by positivity
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_inv_of_pos hfac,
    ←ENNReal.ofReal_inv_of_pos hV,←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [dipole_volume_product P R,hj,orbitFirstComplexity_eq]
  dsimp only [allocationIntegralTerm,twoSideAllocation,R]
  ring

/-- Original physical occurrence, including every geometric tuple, is bounded
by the same complete allocation. The original r! and model volume stay explicit. -/
theorem orbit_occurrence_allocation_bound (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) {g n r : ℕ}
    (hg : 3 ≤ g) (hn : 1 ≤ n) (hr : 0 < r) (o : TwoSideOrbit T g n r)
    (u : ℝ) (hu : 0 ≤ u) :
    wpProbability G g n {X | ∃ f : Fin r → H.Primitive g n X,
      orbitLengthPredicate T o.val (2*Real.pi*u*orbitFirstComplexity T hr o) X f} ≤
      ENNReal.ofReal (allocationIntegralTerm P g n
        (twoSideAllocation T hr o).1.val (g+1-r-(twoSideAllocation T hr o).1.val) r
        (cutCuspHistogram (twoSideAllocation T hr o).2 0) u) := by
  exact (original_twoSide_occurrence_integral_bound T MI RG hg hn hr o.val o.property
    (2*Real.pi*u*orbitFirstComplexity T hr o) (by positivity)).trans_eq
    (twoSide_simplex_bound_eq_allocation T hg hn hr o u)

end WP.V5.CompetingCuts
