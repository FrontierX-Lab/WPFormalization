import Mathlib.LinearAlgebra.Prod

/-! Compatibility of two quotient charts is a linear equation before forming the quotient. -/

namespace WP.AlgebraicGeometry

variable {R V W V' W' : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup V'] [Module R V'] [AddCommGroup W'] [Module R W']

private def projection (L : W →ₗ[R] V) : V × W →ₗ[R] V :=
  LinearMap.fst R V W + L.comp (LinearMap.snd R V W)

private theorem projection_inl (L : W →ₗ[R] V) (x : V) :
    projection L (LinearMap.inl R V W x) = x := by
  change x + L 0 = x
  rw [map_zero, add_zero]

/-- Compatibility with a linear map between two split quotient charts is equivalent to the
equation obtained by reading the map on the chosen quotient basis. This tests the actual kernels. -/
theorem actualSplitQuotient_incidence (L : W →ₗ[R] V) (L' : W' →ₗ[R] V')
    (T : V × W →ₗ[R] V' × W') :
    Submodule.map T (projection L).ker ≤ (projection L').ker ↔
      (projection L').comp T =
        ((projection L').comp (T.comp (LinearMap.inl R V W))).comp (projection L) := by
  constructor
  · intro h
    apply LinearMap.ext
    intro z
    let P := projection L
    let Q := (projection L').comp T
    let i := LinearMap.inl R V W
    have hp : z - i (P z) ∈ P.ker := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub]
      exact sub_eq_zero.mpr (projection_inl L (P z)).symm
    have hq : Q (z - i (P z)) = 0 := LinearMap.mem_ker.mp
      (h (Submodule.mem_map_of_mem hp))
    change Q z = Q (i (P z))
    exact sub_eq_zero.mp (by simpa only [map_sub] using hq)
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    apply LinearMap.mem_ker.mpr
    have he := DFunLike.congr_fun h x
    change (projection L') (T x) = _ at he
    rw [he]
    rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]

end WP.AlgebraicGeometry
