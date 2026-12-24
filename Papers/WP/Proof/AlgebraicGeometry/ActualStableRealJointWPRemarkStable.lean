import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRemarkPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionSmoothFibres

/-! Stability of any distinct list of at least three points on the original projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

variable {n : ℕ} (hr : 2 < 2 * 0 + n) (B : StableMarkedCurveFamily G₀ 0 3)
  [Smooth B.prestable.projection] (s : Fin n → Surface (by decide) B)
  (hs : Function.Injective s)

include hr in
theorem stable_reordered : HasFiniteGeometricAutomorphisms
    (reorderPrestable (by decide) B s hs) := by
  intro K _ _ y
  let F := reorderPrestable (by decide) B s hs
  let q := pullback.snd F.projection y
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero y (Spec.algebraMap ℚ ℂ)
  let _ : IsReduced (pullback F.projection y) := actualPointedPrestableGeometricFibre_isReduced F y
  let _ : IsNoetherian (pullback F.projection y) :=
    actualPointedPrestableGeometricFibre_isNoetherian F y
  let h := (actualStableTrinionFibre_markedIso_unique (𝟙 _) B K y).default
  let _ : IrreducibleSpace ↥(pullback F.projection y) :=
    h.iso.hom.homeomorph.irreducibleSpace_iff.mpr
      (WP.Geometry.ProjectiveLineGeometry.projectiveLine_irreducible K)
  let T := F.geometricFibres K y
  let _ : IsProper q := T.proper
  let v := fibreMarks F y
  let u : Fin 3 → _ := v ∘ Sphere.three hr
  have hv : Function.Injective v := by
    intro i j he
    by_contra hn
    let G := cartesianPrestableFamily F y
    let z := IsLocalRing.closedPoint K
    have hij : G.marks i = G.marks j := he
    exact (Set.disjoint_left.mp (G.disjoint hn)) (a := G.marks i z)
      (Set.mem_range_self _) ⟨z, by rw [hij]⟩
  let _ : Finite (MarkedFamilyIso q q u u) :=
    finite_actualIrreducibleThreeMarkedAutomorphisms q T.nodal T.dimension.le u
      (fun i => actualPointedPrestableGeometricFibre_section F y (Sphere.three hr i))
      (hv.comp (Sphere.three hr).injective)
  let r : MarkedFamilyIso q q v v → MarkedFamilyIso q q u u := fun a =>
    ⟨a.iso, a.hom_over, fun i => a.marks (Sphere.three hr i)⟩
  exact Finite.of_injective r (fun _ _ e =>
    MarkedFamilyIso.ext_iso (congrArg (fun a : MarkedFamilyIso q q u u => a.iso) e))

def reordered : StableMarkedCurveFamily G₀ 0 n where
  prestable := reorderPrestable (by decide) B s hs
  stable := stable_reordered hr B s hs

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
