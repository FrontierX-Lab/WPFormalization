import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.PositiveFamilies
import Mathlib.Data.ENat.Lattice

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Finset
open scoped NNReal ENNReal Topology
namespace WP.V5.Spectral.NetLowCount
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal

/-- Literal finite orthonormal actual positive-eigenfunction families.
Repeated values of lam are permitted: their independent functions count
with multiplicity. No eigenvalue sequence or count law is a field. -/
def HasPositiveEigenfamily (X : ProperPointedMeasured) (G : ConformalRealization X)
    (s : ℝ) (k : ℕ) : Prop :=
  ∃ f : Fin k→C(X,ℝ), ∃ lam : Fin k→ℝ,
    (∀ i, IsSmoothRealFunction X G (f i)) ∧
    (∀ i x, positiveLaplacianValue X G (f i) x=lam i*f i x) ∧
    (∀ i, lam i∈Ioc (0:ℝ) s) ∧
    ∀ i j, (∫ x, f i x*f j x ∂X.measure)=if i=j then 1 else 0

/-- The full positive smooth PDE-eigenfunction multiplicity, defined by
actual finite orthonormal families. Infinity is retained until finiteness
is proved; it is never silently totalized to zero. -/
def positiveEigenCount (X : ProperPointedMeasured) (G : ConformalRealization X) (s : ℝ) : ℕ∞ :=
  sSup ((fun k : ℕ => (k:ℕ∞)) '' {k : ℕ | HasPositiveEigenfamily X G s k})

/-- Bounded geometry controls the full actual smooth PDE multiplicity with
no additive constant. The only conditional inputs are the two exact ordinary
local-analysis targets, not a spectral/count/moment assumption. -/
theorem normal_positive_low_count (hLocal : UniformLocalAnalysisTarget)
    (hGreen : CompactConformalGreenTarget)
    (K eps : ℝ) (hK : 0 ≤ K) (heps : 0 < eps) :
    ∃ C s0 : ℝ, 0 < C ∧ 0 < s0 ∧
      ∀ (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
        (G : SmoothRealization X),
        (∀ i z, letI := G.charts
          z∈(G.atlas.chart i).target → |localCurvature G.weight i z| ≤ K) →
        (letI := G.charts; ENNReal.ofReal eps < globalInjectivityRadius G.weight) →
        ∀ s∈Ioc (0:ℝ) s0,
          positiveEigenCount X G.toConformalRealization s ≠ ⊤ ∧
          ((positiveEigenCount X G.toConformalRealization s).toNat:ℝ) ≤
            C*(X.measure univ).toReal*Real.sqrt s := by
  obtain ⟨C,s0,hC,hs0,h⟩ := normal_positive_eigenfamily_bound hLocal hGreen K eps hK heps
  refine ⟨C,s0,hC,hs0,?_⟩
  intro X _ _ G hcurv hinj s hs
  let B := C*(X.measure univ).toReal*Real.sqrt s
  have hB : 0 ≤ B := by dsimp [B];positivity
  have hcount : positiveEigenCount X G.toConformalRealization s ≤ (⌊B⌋₊:ℕ∞) := by
    apply sSup_le
    rintro n ⟨k,hk,rfl⟩
    obtain ⟨f,lam,hf,hE,hL,hO⟩ := hk
    have hh := h X G hcurv hinj s hs (Fin k) f lam hf hE hL hO
    simp only [Fintype.card_fin] at hh
    change (k:ℕ∞) ≤ (⌊B⌋₊:ℕ∞)
    exact_mod_cast (Nat.le_floor_iff hB).mpr hh
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcount,?_⟩
  exact (show ((positiveEigenCount X G.toConformalRealization s).toNat:ℝ) ≤ (⌊B⌋₊:ℝ) by
    exact_mod_cast ENat.toNat_le_of_le_natCast hcount).trans (Nat.floor_le hB)

end WP.V5.Spectral.NetLowCount
