import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedOpened

/-! The remaining law is a sparse cap difference on the prescribed marked pair. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN
open scoped ENNReal

namespace Sweep

open Physical.Surgery ComplexEtale ComplexEtale.Forget

variable (hg : 3 ≤ g) (i : Fin n) (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j)

theorem marked_interval (hi : L i = 0) {R : ℝ} (hR : 0 < R) (hl : R ≤ 1 / 2)
    (hb : R ≤ ShortExit.bound) :
    markedMass hg i L hL R = intervalMass g i L R :=
  (marked_eq hg i L hL hi hR hl hb).trans (pair_interval hg i L hL hR hl hb)

def MarkedTest : Prop :=
  ∀ᶠ R in 𝓝[>] (0 : ℝ), markedMass hg i L hL R =
    Drop.capVolume (g := g) (by omega) i L 0 -
      Drop.capVolume (g := g) (by omega) i L (R ^ 2 / 2)

theorem marked_test (hi : L i = 0) :
    MarkedTest hg i L hL ↔ CapTest (g := g) (by omega) i L := by
  constructor
  · intro h
    filter_upwards [small_radii,h] with R hr he
    exact (marked_interval hg i L hL hi hr.1 hr.2.1 hr.2.2).symm.trans he
  intro h
  filter_upwards [small_radii,h] with R hr he
  exact (marked_interval hg i L hL hi hr.1 hr.2.1 hr.2.2).trans he

def FixedTests : Prop :=
  ∀ (g n : ℕ) (hg : 3 ≤ g) (i : Fin n) (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j),
    L i = 0 → 2 * n + (active L).card < 3 * g - 3 → MarkedTest hg i L hL

def ShrinkingTests : Prop :=
  ∀ (g n : ℕ) (hg : 3 ≤ g) (i : Fin n) (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j),
    L i = 0 → 2 * n + (active L).card < 3 * g - 3 →
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ht : 0 < t,
      MarkedTest hg i (fun j => t * L j) (fun j => mul_nonneg ht.le (hL j))

theorem fixed_tests : Descendant.PrimitiveBoundary ↔ FixedTests := by
  rw [fixed_iff]
  constructor <;> intro h g n hg i L hL hi hn
  · exact (marked_test hg i L hL hi).mpr (h g n hg i L hL hi hn)
  exact (marked_test hg i L hL hi).mp (h g n hg i L hL hi hn)

theorem shrinking_tests : Descendant.PrimitiveBoundary ↔ ShrinkingTests := by
  rw [small_iff]
  constructor <;> intro h g n hg i L hL hi hn
  · filter_upwards [h g n hg i L hL hi hn] with t ht hp
    exact (marked_test _ _ _ _ (by simp [hi])).mpr ht
  filter_upwards [h g n hg i L hL hi hn,self_mem_nhdsWithin] with t ht hp
  exact (marked_test hg i (fun j => t * L j) _ (by simp [hi])).mp (ht hp)

theorem higher_shrinking : HigherBoundary ↔ ShrinkingTests :=
  actual_boundary_from_three.symm.trans shrinking_tests

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
